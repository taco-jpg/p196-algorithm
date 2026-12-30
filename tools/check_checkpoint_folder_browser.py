#!/usr/bin/env python3
"""Check that the checkpoint browser covers only current immediate tracked folders.

This is a navigation check, not a historical manifest or compilation audit.
Use the normal reference checker for individual document link resolution.
"""
from __future__ import annotations

import argparse
from collections import Counter
import os
from pathlib import Path
import re
import subprocess

from check_references import destinations

ROOT = Path(__file__).resolve().parents[1]
BROWSER = "research/checkpoints/README.md"


def tracked_checkpoint_dirs(root: Path, ref: str) -> set[str]:
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1")
    commit = subprocess.check_output(
        ["git", "-C", str(root), "rev-parse", "--verify", "--end-of-options", ref + "^{commit}"],
        text=True, env=env).strip()
    # Do not recurse: nested historical snapshot trees are not current
    # checkpoint folders and must never inflate the directory count.
    listing = subprocess.check_output(
        ["git", "-C", str(root), "ls-tree", "-d", "-z", commit + ":research/checkpoints"],
        env=env)
    result = set()
    for record in listing.split(b"\0"):
        if not record:
            continue
        fields, name = record.split(b"\t", 1)
        mode, kind, _ = fields.split()
        if mode != b"040000" or kind != b"tree" or b"/" in name:
            raise ValueError("unexpected immediate checkpoint tree record")
        result.add(name.decode("utf-8"))
    return result


def check_browser(text: str, expected: set[str]) -> list[str]:
    errors = []
    actual = Counter(
        dest[:-1] for _, dest, _ in destinations(text)
        if dest not in {"./", "../"} and re.fullmatch(r"[^/#]+/", dest)
    )
    missing = sorted(expected - actual.keys())
    extra = sorted(actual.keys() - expected)
    repeated = sorted(name for name, count in actual.items() if count != 1)
    if missing:
        errors.append("missing immediate checkpoint folders: " + ", ".join(missing))
    if extra:
        errors.append("not current immediate checkpoint folders: " + ", ".join(extra))
    if repeated:
        errors.append("duplicate immediate checkpoint folder links: " + ", ".join(repeated))
    totals = re.findall(r"\((\d+) folders\)", text.split("## Jump to a problem", 1)[0])
    if totals != [str(len(expected))]:
        errors.append("incorrect or missing top-level folder count")
    return errors


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tree-ref", default="HEAD",
                        help="exact commit/tree ref to compare (default HEAD)")
    args = parser.parse_args(argv)
    try:
        expected = tracked_checkpoint_dirs(ROOT, args.tree_ref)
        errors = check_browser((ROOT / BROWSER).read_text(encoding="utf-8"), expected)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))
    if errors:
        parser.error("\n".join(errors))
    print(f"Checkpoint browser covers all {len(expected)} current immediate tracked folders.")


if __name__ == "__main__":
    main()
