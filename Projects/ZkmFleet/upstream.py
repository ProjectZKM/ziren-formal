"""Run the pinned bridge, controller and node tests, or the bounded recovery model."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from source import WORK, download, unpack_fleet

TLC = "v1.8.0"
SHA = "649f217632db06cd5ae2f6e4fc82a0ea0872e6471f7b6b59fe19a3e02db5abdf"
CASES = [
    "commands_survive_restart_and_completed_launch_is_not_replayed",
    "offline_worker_and_terminal_without_cleanup_keep_reservations",
    "stale_lease_is_ignored_and_a_purged_record_is_not_imported_again",
    "cancellation_before_launch_ack_releases_only_after_node_confirms",
    "a_launch_the_node_has_no_room_for_waits_in_the_queue_again",
    "restart_repairs_stop_intent_written_before_its_command",
    "completion_racing_preemption_does_not_restart_completed_work",
    "quota_priority_and_namespace_scoped_preemption_are_central",
]


def native(repo, stage):
    env = dict(os.environ, XDG_STATE_HOME=str(stage / "state"), XDG_CONFIG_HOME=str(stage / "config"),
               XDG_DATA_HOME=str(stage / "data"), CARGO_TARGET_DIR=str(WORK / "fleet-native"),
               RUSTUP_TOOLCHAIN="nightly-2026-09-17")
    env.setdefault("CARGO_PROFILE_TEST_DEBUG", "0")
    subprocess.run([sys.executable, "-m", "pytest", "-q",
                    *[f"tests/test_{s}.py" for s in ("ledger", "job_recovery", "node", "preempt")]],
                   cwd=repo / "bridge", check=True, env=env)
    cargo = ["cargo", "test", "--locked", "-p"]
    log = subprocess.check_output(cargo + ["fleet-scheduler", "--lib", "--", *CASES],
                                  cwd=repo, text=True, env=env)
    print(log, end="")
    for case in CASES:
        if f"::{case} ... ok" not in log:
            raise SystemExit(f"Expected scheduler test did not pass: {case}")
    subprocess.run(cargo + ["fleet-node", "--bin", "fleet-node"], cwd=repo, check=True, env=env)


def recover(stage):
    jar = WORK / "tools" / f"tla2tools-{TLC}.jar"
    download(f"https://github.com/tlaplus/tlaplus/releases/download/{TLC}/tla2tools.jar", jar, SHA)
    for suffix in (".cfg", ".tla"):
        shutil.copy(Path(__file__).resolve().parent / "Recovery" / ("Batch" + suffix), stage)
    cfg = (stage / "Batch.cfg").read_text()
    for quota in (1, 2):
        (stage / "Batch.cfg").write_text(cfg.replace("Quota = 2", f"Quota = {quota}"))
        subprocess.run(["java", "-XX:+UseParallelGC", "-Xmx2g", "-jar", jar,
                        "-workers", "2", "-metadir", f"states/{quota}",
                        "-config", "Batch.cfg", "Batch.tla"], cwd=stage, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=["native", "recovery"])
    args = parser.parse_args()
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as tmp:
        stage = Path(tmp)
        if args.suite == "native":
            native(unpack_fleet(stage), stage)
        else:
            recover(stage)
