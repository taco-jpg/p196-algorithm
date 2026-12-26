#!/usr/bin/env python3
"""Run the pinned next9 final checker; this does not compile or replay proofs."""
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
packet = Path(__file__).resolve(strict=True).parent
path = packet / "restore_inputs.py"
assert path.is_file() and not path.is_symlink()
raw = path.read_bytes()
manifest = json.loads((packet / "candidate-inputs.json").read_text(encoding="utf-8"))
assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == manifest["restorer_source_git_blob"]
spec = importlib.util.spec_from_file_location("correlated_zero_prefix9_final_source_checker", path)
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.finish_after_and_check()
