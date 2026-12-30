#!/usr/bin/env python3
"""Compatibility preparation CLI for the canonical archived Lean runner.

This command never compiles Lean. The sole source/registry preparation
implementation is verify_archive.prepare; both entry points use it.
"""
import argparse
import json
from pathlib import Path

import verify_archive


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", nargs="?", type=Path,
                        help="New directory outside this repository; must not exist")
    parser.add_argument("--archive", type=Path,
                        default=verify_archive.ROOT / "calculation/math_v7.zip")
    parser.add_argument("--plan", action="store_true",
                        help="Inspect source/import/endpoint counts without creating a project")
    args = parser.parse_args()
    archive = args.archive.resolve()
    if args.plan:
        print(json.dumps(verify_archive.plan(archive), indent=2))
        return 0
    if args.destination is None:
        parser.error("provide a new destination directory, or use --plan")
    destination = args.destination.resolve()
    if destination == verify_archive.ROOT or destination.is_relative_to(verify_archive.ROOT):
        parser.error("destination must be outside the active repository")
    if destination.exists():
        parser.error("destination already exists; choose a new directory")
    manifest = verify_archive.prepare(archive, destination)
    print(json.dumps({key: manifest[key] for key in (
        "archive_lean_members", "active_dependency_modules", "archive_final_theorems", "status")}, indent=2))
    print(f"Prepared: {destination}")
    print("Canonical manifest: archive-preparation.json")
    print("No Lean compilation, kernel replay, or axiom audit has run.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
