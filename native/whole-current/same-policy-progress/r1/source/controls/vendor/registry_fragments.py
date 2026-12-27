"""Read the canonical endpoint registry, including subject directories.

Registry discovery is shared by proof verification and repository inventories.
It does not infer project identities from subject-directory names, follow links,
or silently accept duplicate JSON keys or duplicate project registrations.
"""
from __future__ import annotations

import json
import os
from pathlib import Path


class RegistryError(ValueError):
    """A registry payload or its physical layout is ambiguous or invalid."""


def _unique_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise RegistryError(f"Duplicate JSON key: {key!r}")
        result[key] = value
    return result


def decode_registry(text, name):
    """Parse JSON without allowing later duplicate fields to hide earlier ones."""
    try:
        return json.loads(text, object_pairs_hook=_unique_keys)
    except (ValueError, TypeError) as error:
        raise RegistryError(f"{name}: invalid registry JSON ({error})") from error


def fragment_paths(directory):
    """Return all regular JSON fragments; nested Lake caches are not inputs."""
    directory = Path(directory)
    if directory.is_symlink():
        raise RegistryError(f"Registry directory is a symlink: {directory}")
    if not directory.exists():
        return []
    if not directory.is_dir():
        raise RegistryError(f"Registry fragment root is not a directory: {directory}")
    paths, basenames = [], {}
    for parent, dirs, files in os.walk(directory, followlinks=False):
        dirs[:] = sorted(name for name in dirs if name != ".lake")
        for name in dirs:
            child = Path(parent) / name
            if child.is_symlink():
                raise RegistryError(f"Registry subject directory is a symlink: {child}")
        for name in sorted(files):
            if not name.endswith(".json"):
                continue
            path = Path(parent) / name
            if path.is_symlink() or not path.is_file():
                raise RegistryError(f"Registry fragment is not a regular file: {path}")
            if name in basenames:
                raise RegistryError(f"Duplicate registry fragment basename {name!r}: "
                                    f"{basenames[name]} and {path}")
            basenames[name] = path
            paths.append(path)
    return sorted(paths)


def parse_fragment(text, name):
    """Return the single explicitly registered project and its contract."""
    fragment = decode_registry(text, name)
    if not isinstance(fragment, dict) or len(fragment) != 1:
        raise RegistryError(f"Invalid registry fragment: {name}: "
                            "must contain exactly one explicitly named project")
    project, entry = next(iter(fragment.items()))
    if not isinstance(project, str) or not project:
        raise RegistryError(f"Invalid registry fragment: {name}: project identity must be nonempty")
    if not isinstance(entry, dict):
        raise RegistryError(f"Invalid registry fragment: {name}: project contract must be an object")
    return project, entry
