#!/usr/bin/env python3
"""Create a sparse Lean worker from GitHub, a managed seed or a retained cache.

Run python3 tools/lean_worker.py --help. See tools/README.md for restoration
and the full-tree checks that must run outside a sparse checkout.
"""

import argparse
from functools import partial
import os
from pathlib import Path
import re
import subprocess

REMOTE = "https://github.com/taco-jpg/p196-algorithm.git"
BASE = "refs/p196/worker-base"
# Cone mode would also pull the large release archives in calculation/.
PATTERNS = (
    "/*", "!/*/", "/lean/", "/tools/",
    "/calculation/new_structures/certificates/two-epoch-alert-regressions/",
    "/calculation/decimal_frontier/lattice_kinks/data/lat_p12m9.txt",
    # The same two inputs in the proposed topic layout (519f1ffb).
    "/calculation/certificates/trace-checking/two-epoch-alert-regressions/test_alert_check.py",
    "/calculation/boundaries/periodic-lattice-centres/data/lat_p12m9.txt",
)


def git(directory, *args, env=None):
    # Hooks and shells can otherwise redirect a new worker to an unrelated index.
    if env is None:
        env = os.environ.copy()
    for name in ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE",
                 "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES",
                 "GIT_SHALLOW_FILE", "GIT_NAMESPACE"):
        env.pop(name, None)
    return subprocess.check_output(
        ["git", "-C", str(directory), *args], text=True, env=env
    ).strip()


def create(destination, *, branch="main", seed=None, cache=None, expect=None,
           allow_cache_mtime=False):
    """Create a detached worktree. Never sparsify an existing checkout."""
    if destination.exists() or destination.is_symlink():
        raise ValueError(f"destination already exists: {destination}")
    destination = destination.resolve()
    if expect is not None and not re.fullmatch("[0-9a-f]{40}", expect):
        raise ValueError("--expect requires the complete lowercase commit SHA")

    if cache is None:
        if allow_cache_mtime:
            raise ValueError("--allow-cache-mtime requires --cache")
        for parent in destination.parents:
            dotgit = parent / ".git"
            if (dotgit.is_file() or (dotgit / "HEAD").is_file()
                    or ((parent / "HEAD").is_file() and (parent / "objects").is_dir())):
                raise ValueError("place the worker outside existing repositories")
    checkout = partial(git, destination)
    if cache is not None:
        if expect is None or seed is not None or branch != "main":
            raise ValueError("--cache requires --expect and cannot use --seed or --branch")
        import worker_cache

        worker_cache.init_seed(destination, cache, expect, allow_cache_mtime=allow_cache_mtime)
        checkout = partial(git, destination, env=worker_cache.environment())
        commit = expect
    elif seed is None:
        git(Path.cwd(), "clone", "--quiet", "--depth=1", "--single-branch",
            "--no-tags", "--filter=blob:none", "--no-checkout",
            "--branch", branch, "--", REMOTE, str(destination))
        commit = git(destination, "rev-parse", "--verify", "HEAD^{commit}")
    else:
        seed = seed.resolve()
        admin = seed / ".git"
        if not admin.is_dir() or admin.is_symlink():
            raise ValueError("--seed requires the original manager, not a linked worker")
        if hasattr(os, "getuid") and admin.stat().st_uid != os.getuid():
            raise ValueError("use a seed managed by the current user")
        if (admin / "objects/info/alternates").exists():
            raise ValueError("use --cache and --expect again for a private offline worker")
        if Path(git(seed, "rev-parse", "--show-toplevel")).resolve() != seed:
            raise ValueError("--seed must name the root of a worker checkout")
        entries = git(seed, "worktree", "list", "--porcelain", "-z").split("\0")
        for entry in entries:
            if entry.startswith("worktree ") and Path(entry[9:]).resolve() in destination.parents:
                raise ValueError("place the new worker outside all linked worktrees")
        try:
            if git(seed, "config", "--local", "--get", "remote.origin.url") != REMOTE:
                raise ValueError("--seed has a different origin")
            commit = git(seed, "rev-parse", "--quiet", "--verify", BASE + "^{commit}")
        except subprocess.CalledProcessError as error:
            raise ValueError("--seed must be a worker created by this helper") from error

    if expect is not None and commit != expect:
        raise ValueError(f"expected {expect}, got {commit}. No files checked out.")
    if seed is not None:
        git(seed, "worktree", "add", "--quiet", "--no-checkout", "--detach",
            str(destination), commit)

    # Set the patterns first so Git batches the selected missing blobs.
    checkout("sparse-checkout", "set", "--no-cone", *PATTERNS)
    checkout("checkout", "--quiet", "--detach", commit)
    if checkout("rev-parse", "HEAD") != commit:
        raise ValueError("checkout did not stay at the selected commit")
    if checkout("write-tree") != checkout("rev-parse", commit + "^{tree}"):
        raise ValueError("index does not preserve the complete Git tree")
    checkout("diff-files", "--quiet")
    if seed is None:
        # Keep the full path/mode/blob mapping even after the worker changes HEAD.
        checkout("update-ref", BASE, commit, "")
    return commit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="new checkout directory")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--branch", default="main", help="branch for a new filtered clone")
    source.add_argument("--seed", type=Path, help="reuse the object store of a worker created here")
    source.add_argument("--cache", type=Path, metavar="OBJECTS",
                        help="borrow a complete, retained object store offline on a read-only "
                             "mount by default (requires --expect, repeat per worker)")
    parser.add_argument("--allow-cache-mtime", action="store_true",
                        help="use --cache on writable storage only with owner permission "
                             "for Git to refresh object and pack timestamps")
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
