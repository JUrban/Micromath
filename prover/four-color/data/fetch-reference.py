#!/usr/bin/env python3
"""Optional small, hash-checked reference download; never used by tests."""
from pathlib import Path
import hashlib
import subprocess

root = Path(__file__).resolve().parents[3]
target = root / "build/four-color/reference"
target.mkdir(parents=True, exist_ok=True)
revision = Path(__file__).with_name("reference.revision").read_text().strip()
base = f"https://raw.githubusercontent.com/rocq-community/fourcolor/{revision}/"
for line in Path(__file__).with_name("reference.sha256").read_text().splitlines():
    digest, name = line.split()
    path = target / name
    if path.exists() and hashlib.sha256(path.read_bytes()).hexdigest() == digest:
        continue
    url = base + ("" if name == "LICENSE" else "theories/proof/") + name
    temporary = path.with_suffix(path.suffix + ".download")
    try:
        subprocess.run(["curl", "-fsSL", "--max-time", "60", url, "-o", str(temporary)], check=True)
        if hashlib.sha256(temporary.read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Reference changed: {url}; review before updating the pinned hash")
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)
print(target)
