#!/usr/bin/env python3
"""Create a new partial Lean checkout or attach a worker to an existing seed.

Run python3 tools/lean_worker.py --help. See tools/README.md for restoration
and the full-tree checks that must run outside a sparse checkout.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess

REMOTE = "https://github.com/taco-jpg/p196-algorithm.git"
BASE = "refs/p196/worker-base"
# Cone mode would also pull the large release archives in calculation/.
PATTERNS = (
    "/*", "!/*/", "/lean/", "/tools/",
    "/calculation/new_structures/U44/",
    "/calculation/decimal_frontier/lattice_kinks/data/lat_p12m9.txt",
    # The same two inputs in the proposed topic layout (519f1ffb).
    "/calculation/certificates/trace-checking/two-epoch-alert-regressions/test_alert_check.py",
    "/calculation/boundaries/periodic-lattice-centres/data/lat_p12m9.txt",
)


def git(directory, *args):
    # Hooks and shells can otherwise redirect a new worker to an unrelated index.
    env = os.environ.copy()
    for name in ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE",
                 "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES",
                 "GIT_SHALLOW_FILE", "GIT_NAMESPACE"):
        env.pop(name, None)
    return subprocess.check_output(
        ["git", "-C", str(directory), *args], text=True, env=env
    ).strip()


def create(destination, *, branch="main", seed=None, expect=None):
    """Create a detached worktree. Never sparsify an existing checkout."""
    if destination.exists() or destination.is_symlink():
        raise ValueError(f"destination already exists: {destination}")
    destination = destination.resolve()
    if expect is not None and not re.fullmatch("[0-9a-f]{40}", expect):
        raise ValueError("--expect requires the complete lowercase commit SHA")

    if seed is None:
        git(Path.cwd(), "clone", "--quiet", "--depth=1", "--single-branch",
            "--no-tags", "--filter=blob:none", "--no-checkout",
            "--branch", branch, "--", REMOTE, str(destination))
        commit = git(destination, "rev-parse", "--verify", "HEAD^{commit}")
    else:
        seed = seed.resolve()
        if Path(git(seed, "rev-parse", "--show-toplevel")).resolve() != seed:
            raise ValueError("--seed must name the root of a worker checkout")
        entries = git(seed, "worktree", "list", "--porcelain", "-z").split("\0")
        for entry in entries:
            if entry.startswith("worktree ") and Path(entry[9:]).resolve() in destination.parents:
                raise ValueError("place the new worker outside all linked worktrees")
        try:
            commit = git(seed, "rev-parse", "--quiet", "--verify", BASE + "^{commit}")
        except subprocess.CalledProcessError as error:
            raise ValueError("--seed must be a worker created by this helper") from error

    if expect is not None and commit != expect:
        raise ValueError(f"expected {expect}, got {commit}. No files checked out.")
    if seed is not None:
        git(seed, "worktree", "add", "--quiet", "--no-checkout", "--detach",
            str(destination), commit)

    # Set the patterns first so Git batches the selected missing blobs.
    git(destination, "sparse-checkout", "set", "--no-cone", *PATTERNS)
    git(destination, "checkout", "--quiet", "--detach", commit)
    if git(destination, "rev-parse", "HEAD") != commit:
        raise ValueError("checkout did not stay at the selected commit")
    if git(destination, "write-tree") != git(destination, "rev-parse", commit + "^{tree}"):
        raise ValueError("index does not preserve the complete Git tree")
    git(destination, "diff-files", "--quiet")
    if seed is None:
        # Keep the full path/mode/blob mapping even after the worker changes HEAD.
        git(destination, "update-ref", BASE, commit, "")
    return commit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="new checkout directory")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--branch", default="main", help="branch for a new filtered clone")
    source.add_argument("--seed", type=Path, help="reuse the object store of a worker created here")
    parser.add_argument("--expect", help="require a specific full commit SHA before checkout")
    args = parser.parse_args()
    try:
        commit = create(**vars(args))
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Worker creation failed: {error}\n")
    print(f"{args.destination} at {commit} (detached, sparse). Restore the current tree "
          "with git sparse-checkout disable inside the worker.")


if __name__ == "__main__":
    main()
