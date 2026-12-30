"""Fast repository-wide checks before submitting a KS project to Palomar."""
import os
import re
import subprocess
from pathlib import Path


def module_header(source):
    # Skip leading whitespace, line comments and nested block comments.
    pos = depth = 0
    while pos < len(source):
        if source.startswith("/-", pos):
            depth += 1
            pos += 2
        elif depth and source.startswith("-/", pos):
            depth -= 1
            pos += 2
        elif depth or source[pos].isspace():
            pos += 1
        elif source.startswith("--", pos):
            end = source.find("\n", pos)
            if end < 0:
                return False
            pos = end + 1
        else:
            return bool(re.match(r"module(?=\s|--|/-|$)", source[pos:]))
    return False


def problems(path):
    if path.is_symlink():
        yield "Lean source cannot be a symlink"
        return
    data = path.read_bytes()
    lines = data.count(b"\n") + int(bool(data) and not data.endswith(b"\n"))
    if lines > 10_000:
        yield f"{lines} lines exceeds 10,000"
    if path.name == "Challenge.lean" and (lines > 1000 or len(data) > 100 * 1024):
        yield f"Challenge has {lines} lines and {len(data)} bytes (limits 1,000 and 102,400)"
    if path.name != "lakefile.lean" and not module_header(data.decode("utf-8-sig")):
        yield "expected module header"


if __name__ == "__main__":
    files = subprocess.check_output(["git", "ls-files", "-z", "--", "*.lean"])
    failures = count = 0
    for entry in files.split(b"\0"):
        path = Path(os.fsdecode(entry))
        if not entry or ".lake" in path.parts or ".git" in path.parts:
            continue
        count += 1
        for message in problems(path):
            print(f"{str(path)!r} - {message}")
            failures += 1
    print(f"Checked {count} tracked Lean files, found {failures} problems.")
    raise SystemExit(bool(failures))
