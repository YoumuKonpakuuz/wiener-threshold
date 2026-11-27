"""Build, audit logical dependencies, and replay the project modules with Lean's kernel."""
import os
from pathlib import Path
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
LAKE = shutil.which("lake")


def run(*arguments):
    print("$ lake " + " ".join(arguments), flush=True)
    subprocess.run([LAKE, *arguments], cwd=ROOT, check=True)


def main():
    if not LAKE:
        sys.exit("Install the toolchain named in lean-toolchain and put lake on PATH.")
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    version = subprocess.check_output(
        [LAKE, "env", "lean", "--version"], cwd=ROOT, text=True
    ).strip()
    print(version, flush=True)
    if "version 4.28.0," not in version:
        sys.exit("This release was verified with Lean 4.28.0.")
    # Schedule numerical certificates one module at a time to limit peak memory.
    groups = ["EndCases", "Certificates"]
    for group in groups:
        for source in sorted((ROOT / "Wiener" / group).glob("*.lean")):
            run("build", f"Wiener.{group}.{source.stem}")
    run("build")
    run("env", "lean", "Audit.lean")
    run("env", "leanchecker", "-v", "Wiener")
    print("Source build, dependency audit, and kernel replay passed.", flush=True)


if __name__ == "__main__":
    main()
