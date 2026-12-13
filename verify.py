"""Compile Lean proofs in dependency order, then run the Python examples."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
MODULES = (
    "Cutoff Grammar Linear Bound Unmarked Feedback GeneralLinear Barrier "
    "Lift Instance Nested Compare Branch Predict Trees Recover "
    "Dual Replay Limit Search Expose Reduce Quotient SplitChoice "
    "Closure Adjoin Strict Guard Forest Shift GuardDemo Bridge "
    "GuardSearch Cancel Pieces Factors Compression Probes ProbeCheck ProbeExample "
    "FactorLimit Leading Dickson Commuting Division FreeChange FreePair Generated "
    "Three RecoveredTwo ReplayGuard Block Separate Interpolate Synchronous "
    "Delay DerivativeGuard Escape BlockForest "
).split()
TESTS = ("linear", "balanced", "branch", "guard")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    args = parser.parse_args()
    sources = {p.stem for p in (ROOT / "lean").glob("*.lean")}
    if set(MODULES) != sources or len(MODULES) != len(sources):
        raise SystemExit(f"Check the Lean module list in verify.py. Difference: {sources ^ set(MODULES)}")
    subprocess.run([args.lean, "--version"], check=True, cwd=ROOT)
    with TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        for name in MODULES:
            print(f"Checking {name}", flush=True)
            check = subprocess.run(
                [args.lean, "-o", str(Path(tmp) / f"{name}.olean"), f"{name}.lean"],
                cwd=ROOT / "lean", env=env, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, encoding="utf-8",
            )
            print(check.stdout, end="", flush=True)
            check.check_returncode()
            if "sorryAx" in check.stdout or "declaration uses 'sorry'" in check.stdout:
                raise SystemExit(f"Admitted proof in {name}")
    for test in TESTS:
        subprocess.run([sys.executable, "-B", f"test_{test}.py"],
                       cwd=ROOT / "experiments", check=True)
    print(f"Passed {len(MODULES)} Lean modules and {len(TESTS)} Python test suites.")


if __name__ == "__main__":
    main()
