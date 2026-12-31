"""Run the upstream App tests with isolated scheduler state."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from source import WORK, unpack_fleet

CASES = [
    "persistent_scale_survives_restarts_releases_old_units_and_waits_for_new_capacity",
    "scale_failure_retains_new_reservation_until_confirmed_cleanup_and_can_be_retried",
    "an_app_update_drains_has_the_node_write_the_settings_then_restarts",
    "an_update_the_node_cannot_write_fails_and_leaves_the_app_stopped",
    "a_permanently_refused_launch_fails_the_scale_with_422_and_the_reason",
    "an_app_is_created_on_no_node_and_placed_when_enabled",
    "a_start_whose_deployment_went_away_is_retired_before_it_places_the_app",
    "a_scale_waiting_for_capacity_to_start_can_be_resized",
]

if __name__ == "__main__":
    WORK.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=WORK) as d:
        stage = Path(d)
        src = unpack_fleet(stage)
        env = dict(os.environ, XDG_STATE_HOME=str(stage / "state"),
                   XDG_CONFIG_HOME=str(stage / "config"), XDG_DATA_HOME=str(stage / "data"),
                   CARGO_TARGET_DIR=str(WORK / "fleet-native"), CARGO_BUILD_JOBS="2",
                   CARGO_PROFILE_TEST_DEBUG="0", RUSTUP_TOOLCHAIN="nightly-2026-09-17")
        result = subprocess.check_output(
            ["cargo", "test", "--locked", "-p", "fleet-scheduler", "--lib", "--",
             "--test-threads=2", *CASES], cwd=src, env=env, text=True)
        print(result, end="")
        for case in CASES:
            if f"::{case} ... ok" not in result:
                raise SystemExit(f"Missing passing Fleet test {case}")
