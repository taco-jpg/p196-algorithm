#!/usr/bin/env python3
"""Reauthenticate parent239/423 and bind the current native9 result, without Lean execution."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys

sys.dont_write_bytecode = True
root = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/ten-four-eighteen-nine-nine-source"
manifest_path = packet / "candidate-inputs.json"
core_path = packet / "restore_inputs.py"
if manifest_path.is_symlink() or core_path.is_symlink():
    raise RuntimeError("Redirected current manifest or CORE")
manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
raw = core_path.read_bytes()
blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
if blob != manifest["restorer_source_git_blob"]:
    raise RuntimeError("Current exact CORE differs")
loader = importlib.util.spec_from_file_location("native9_final_current_core", core_path)
if loader is None or loader.loader is None:
    raise RuntimeError("Current final CORE loader unavailable")
t = importlib.util.module_from_spec(loader)
loader.loader.exec_module(t)
if manifest != t.expected_manifest(blob, manifest["base_commit"]):
    raise RuntimeError("Complete current manifest differs")
if t.git_blob(t.regular_bytes(packet, "check.py")) != manifest["helper_blobs"]["check.py"]:
    raise RuntimeError("Current checker source differs")
t.finish_after_and_check()
