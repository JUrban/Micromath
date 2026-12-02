#!/usr/bin/env python3
"""Fetch the pinned Rocq reference files and CaDiCaL sources for a fresh run."""

from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CADICAL_URL = "https://github.com/arminbiere/cadical.git"
CADICAL_REVISION = "c60730422e758ef1cebe7aeddf2dda31c996bf04"  # rel-3.0.1


def git(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args], text=True, timeout=180).strip()


def check_cadical(directory):
    if (not (directory / ".git").exists() or
            git(directory, "rev-parse", "HEAD") != CADICAL_REVISION or
            git(directory, "status", "--porcelain", "--untracked-files=no")):
        raise ValueError(f"{directory} must be a clean CaDiCaL checkout at {CADICAL_REVISION}")


def fetch_cadical(directory):
    if not directory.exists():
        with tempfile.TemporaryDirectory(prefix=".cadical-", dir=directory.parent) as temporary:
            checkout = Path(temporary) / "checkout"
            subprocess.run(["git", "init", "--quiet", checkout], check=True)
            git(checkout, "remote", "add", "origin", CADICAL_URL)
            git(checkout, "fetch", "--quiet", "--depth=1", "origin", CADICAL_REVISION)
            git(checkout, "checkout", "--quiet", "--detach", "FETCH_HEAD")
            check_cadical(checkout)
            checkout.rename(directory)
    check_cadical(directory)
    print(f"CaDiCaL {CADICAL_REVISION} at {directory}")


def main():
    subprocess.run([sys.executable, HERE / "fetch-reference.py"], check=True)
    fetch_cadical(ROOT / "sat/cadical")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(f"Dependency download failed: {error}")
