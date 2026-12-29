"""Create an offline worker seed against a trusted, retained Git object store.

The new seed owns its index, shallow boundary, refs and configuration. Only
objects are read from the donor, which must outlive the worker.
"""

import os
from pathlib import Path
import re
import subprocess


def environment():
    """Keep inherited Git paths, configuration and network transports out."""
    return {
        "PATH": os.environ.get("PATH", os.defpath),
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": os.devnull,
        "GIT_ATTR_NOSYSTEM": "1",
        "GIT_NO_REPLACE_OBJECTS": "1",
        "GIT_NO_LAZY_FETCH": "1",
        "GIT_ALLOW_PROTOCOL": "",
        "GIT_TERMINAL_PROMPT": "0",
    }


def _destination(destination: Path) -> Path:
    if os.path.lexists(destination) or destination.name in ("", ".", "..", ".git"):
        raise ValueError(f"expected a new worker directory: {destination}")
    parent = destination.parent.resolve(strict=True)
    for directory in (parent, *parent.parents):
        gitdir = directory / ".git"
        if (gitdir.is_file() or (gitdir / "HEAD").is_file()
                or ((directory / "HEAD").is_file() and (directory / "objects").is_dir())):
            raise ValueError("place the worker outside existing repositories")
    return parent / destination.name


def init_seed(destination: Path, object_dir: Path, commit: str) -> None:
    """Initialize a private, detached depth-one seed for lean_worker's checkout."""
    if not commit or not re.fullmatch("[0-9a-f]{40}", commit):
        raise ValueError("--cache requires --expect with a full lowercase commit SHA")
    objects = object_dir.resolve(strict=True)
    if (objects.name != "objects" or not objects.is_dir()
            or not (objects.parent / "HEAD").is_file()
            or any(c in str(objects) for c in "\r\n")):
        raise ValueError("--cache requires a Git objects directory")
    if hasattr(os, "getuid") and objects.stat().st_uid != os.getuid():
        raise ValueError("use an object cache owned by the current user")
    for name in ("alternates", "http-alternates"):
        if os.path.lexists(objects / "info" / name):
            raise ValueError("the cache must not depend on other object stores")
    destination = _destination(destination)
    destination.mkdir(mode=0o700)

    def git(*args):
        return subprocess.check_output(
            ["git", "-C", str(destination), *args], env=environment()
        )

    git("init", "--quiet", "--template=", "--object-format=sha1")
    private = destination / ".git"
    (private / "objects/info/alternates").write_bytes(os.fsencode(objects) + b"\n")
    if git("cat-file", "-t", commit).strip() != b"commit":
        raise ValueError("--expect must identify a commit directly")
    (private / "shallow").write_text(commit + "\n", encoding="ascii")

    # Check the whole snapshot, including files outside the sparse patterns.
    # Listing object IDs reads trees and checks existence without copying blobs.
    listing = git("rev-list", "--objects", "--no-object-names", "--missing=print", commit)
    if b"?" in listing:
        raise ValueError("cache lacks objects required to restore this commit")
    git("update-ref", "--no-deref", "HEAD", commit)
