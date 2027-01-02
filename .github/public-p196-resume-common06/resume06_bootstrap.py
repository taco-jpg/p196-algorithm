#!/usr/bin/env python3
"""Load the immutable completed-run verifier; importing performs no acquisition."""
from pathlib import Path
import hashlib
import importlib.util
import sys

PACKAGE = Path(__file__).resolve().parent
ANTECEDENT = PACKAGE / "antecedents/resume7768"
NATIVE_PIN = {"bytes": 29222, "git_blob": "dddb7ed18ad4d77f8d5ed2b270650c3db0cc26ad", "sha256": "208e78f60d2bd517e75f6e1db0d3cf8bd04d1c3924e0abf82ddd47a5b8a26b03"}


def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def load(path, expected, namespace):
    path = Path(path)
    if path.is_symlink() or not path.is_file() or path.stat().st_size > 16777216:
        raise ValueError("Ordinary bounded complete continuation source")
    raw = path.read_bytes()
    if pin(raw) != expected:
        raise ValueError("Whole selected continuation source: " + path.name)
    key = namespace + "_" + expected["git_blob"]
    prior = sys.modules.get(key)
    if prior is not None:
        if getattr(prior, "__file__", None) != str(path.resolve()) or getattr(prior, "_resume06_identity", None) != expected:
            raise ValueError("No substituted selected source module")
        return prior
    spec = importlib.util.spec_from_file_location(key, path.resolve())
    module = importlib.util.module_from_spec(spec)
    sys.modules[key] = module
    try:
        spec.loader.exec_module(module)
        if path.read_bytes() != raw:
            raise ValueError("Source changed during authenticated import")
        module._resume06_identity = expected
    except BaseException:
        if sys.modules.get(key) is module:
            sys.modules.pop(key, None)
        raise
    return module


if (PACKAGE / "antecedents").is_symlink() or ANTECEDENT.is_symlink() or ANTECEDENT.resolve().parent != PACKAGE / "antecedents":
    raise ValueError("Exact nested original continuation package")
N = load(ANTECEDENT / "resume_native.py", NATIVE_PIN, "resume06_literal_native")
R, B, C, P, S, V, D, K = N.R, N.B, N.C, N.P, N.S, N.V, N.D, N.K


def local_module(name, expected):
    if Path(name).name != name:
        raise ValueError("Exact current continuation module name")
    return load(PACKAGE / name, expected, "resume06_current")
