"""Time checked requests on alternating resident processes, including dispatch and replies."""
import json
from statistics import median
import subprocess
from time import perf_counter


def require(test, message):
    if not test:
        raise ValueError(message)


class Client:
    def __init__(self, stack, cmd, log):
        self.log = stack.enter_context(log.open("x"))
        start = perf_counter()
        self.process = stack.enter_context(subprocess.Popen(
            cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True))
        stack.callback(self.process.stdin.close)
        self.audits = []
        while not (entry := self.read()).get("ready"):
            self.audits.append(entry)
        self.start_ms = (perf_counter() - start) * 1000

    def read(self):
        raw = self.process.stdout.readline()
        require(raw, "resident process terminated before completing request")
        self.log.write(raw)
        return json.loads(raw)

    def send(self, chip, group, factor, count=1):
        start = perf_counter()
        self.process.stdin.write(f"{chip} {group} {factor} {count}\n")
        self.process.stdin.flush()
        records = [self.read() for _ in range(count)]
        for i, r in enumerate(records, 1):
            require((r["chip"], r["group"], r["factor"], r["trial"]) == (chip, group, factor, i),
                    "unexpected response")
        return records, (perf_counter() - start) * 1000

    def warm(self):
        self.process.stdin.write("warm\n")
        self.process.stdin.flush()
        return self.read()["prewarm_ms"]

    def finish(self):
        self.process.stdin.close()
        require(self.process.wait(timeout=60) == 0, "resident process failure")


def rotate(clients, requests, rounds):
    """Pair modes by input and round. Exclude one warm-up for each input."""
    modes = list(clients)
    samples = {m: {} for m in modes}
    for trial in range(rounds + 1):
        for index, (chip, group, factor) in enumerate(requests):
            offset = (index + trial + 1) % len(modes)
            for m in modes[offset:] + modes[:offset]:
                [r], ipc = clients[m].send(chip, group, factor)
                require(r["selected"] in (("cpu", "cuda") if m in ("auto", "baseline") else (m,)),
                        "unexpected device")
                if trial:
                    key = (chip, group, r["rows"], factor)
                    samples[m].setdefault(key, []).append(dict(r, ipc_ms=ipc))
    for client in clients.values():
        client.finish()
    keys = samples[modes[0]].keys()
    require(keys and all(table.keys() == keys and all(len(v) == rounds for v in table.values())
                         for table in samples.values()), "incomplete timing pairs")
    return samples


def profile(samples, workers, init_ms):
    """Only real training groups and their prefixes may set policy."""
    require(init_ms > 0 and samples["cpu"].keys() == samples["cuda"].keys(), "bad calibration")
    lines = [f"zf-row-cost-v2 {workers} {round(init_ms*1e6)}"]
    seen = set()
    for key in sorted(samples["cpu"]):
        chip, group, n, _ = key
        require((chip, n) not in seen and (group == "real" or group.startswith("prefix")),
                "duplicate or ineligible training job")
        seen.add((chip, n))
        costs = []
        for mode in ("cpu", "cuda"):
            batch = samples[mode][key]
            require(batch and all((r["split"], r["chip"], r["group"], r["rows"], r["selected"]) ==
                                  ("train", chip, group, n, mode) for r in batch), "bad training record")
            costs.append(max(1, round(median(r["total_ms"] for r in batch) * 1e6)))
        lines.append(f"{chip} {n} {costs[0]} {costs[1]}")
    return "\n".join(lines) + "\n"


def paired_profile(samples, workers, init_ms):
    """Express a paired median gain relative to CPU, retaining setup separately."""
    legacy = profile(samples, workers, init_ms)
    header, *costs = legacy.splitlines()
    lines = [header.replace("v2", "v3")]
    for key, line in zip(sorted(samples["cpu"]), costs, strict=True):
        chip, rows, elapsed, _ = line.split()
        gains = [round((a["total_ms"] - b["total_ms"]) * 1e6)
                 for a, b in zip(samples["cpu"][key], samples["cuda"][key], strict=True)]
        # Isolated large CPU stalls must not select CUDA. Require a strict
        # majority and at least four pairs to relax the original 5% guard.
        if len(gains) < 4:
            return legacy
        saving = round(median(gains)) if sum(g > 0 for g in gains) * 2 > len(gains) else 0
        lines.append(f"{chip} {rows} {elapsed} {max(1, int(elapsed)-saving)}")
    return "\n".join(lines) + "\n"


def stable_profile(profiles):
    """A median of signed gains limits the effect of one noisy calibration epoch."""
    require(profiles and len(profiles) % 2 == 1, "need an odd number of profiles")
    parsed = []
    setups = []
    workers = None
    for p in profiles:
        header, *body = p.splitlines()
        version, n, init = header.split()
        require(version == "zf-row-cost-v3" and int(init) > 0, "not a paired profile")
        require(workers in (None, n), "worker count changed")
        workers = n
        setups.append(int(init))
        row = {}
        for line in body:
            chip, size, cpu, gpu = line.split()
            key = chip, int(size)
            require(key not in row and min(int(cpu), int(gpu)) > 0, "bad profile row")
            row[key] = int(cpu), int(cpu) - int(gpu)
        require(row and (not parsed or row.keys() == parsed[0].keys()), "calibration grid changed")
        parsed.append(row)
    result = [f"zf-row-cost-v3 {workers} {median(setups)}"]
    for chip, rows in sorted(parsed[0]):
        costs, gains = zip(*(r[chip, rows] for r in parsed), strict=True)
        cpu = median(costs)
        result.append(f"{chip} {rows} {cpu} {max(1, cpu - median(gains))}")
    return "\n".join(result) + "\n"
