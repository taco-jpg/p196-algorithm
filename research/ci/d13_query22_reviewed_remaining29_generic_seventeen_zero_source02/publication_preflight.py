# Insert after the ordinary caller/public-file preflight and before any native gate.
# root, pinfile, c, digest, hashlib, json and os are supplied by that preflight.
envelope_path = root / "CALLER_ENVELOPE.json"
assert envelope_path.is_file() and not envelope_path.is_symlink()
assert 0 < envelope_path.stat().st_size <= 8 * 1024**2
assert digest(envelope_path) == os.environ["CALLER_ENVELOPE_SHA256"]
envelope = json.loads(envelope_path.read_text())
assert envelope["schema"] == "p196.exact-publication-caller-envelope.v1"
assert envelope["status"] == "BOUND_EXACT_REMAINING29_GENERIC_SEVENTEEN_ZERO_SOURCE02_CALLER"
assert envelope["native_guard"] == "query22_reviewed_remaining29_generic_seventeen_zero_source02_native01"
assert envelope["inventory_blob"] == "139bc3dceeaa67e240039c4d965d32daaf3cdcfc"
assert envelope["branch"] == c["branch"] == os.environ["GITHUB_REF_NAME"]
assert envelope["repository_path"] == envelope_path.as_posix()
assert envelope_path.as_posix() not in c["public_files"]
order = c["target_order"]
assert order == envelope["target_order"] and len(order) == len(set(order)) == 29
assert hashlib.sha256(json.dumps(order, separators=(",", ":")).encode()).hexdigest() == "3b0d4b1bbed8c857432091fe7b2a9f51a3f580bcd7481420e8d6511b03cd319e"
assert set(c["targets"]) == set(order)
assert sum(len(c["targets"][n]["endpoints"]) for n in order) == envelope["endpoint_audit_count"] == 44
raw = pinfile.read_bytes()
declared = envelope["source_pins"]
assert declared["file"] == "source_pins.json" and type(declared["bytes"]) is int
assert 0 < len(raw) == declared["bytes"] <= 32 * 1024**2
assert hashlib.sha256(raw).hexdigest() == declared["sha256"] == os.environ["PINS_SHA256"]
assert hashlib.sha1(("blob " + str(len(raw)) + "\0").encode() + raw).hexdigest() == declared["blob"]
helper = c["publication_helper"]
assert all(helper[k] == envelope["publication_helper"][k] for k in ("blob", "sha256", "bytes"))
helper_path = root / "accepted_object_publication29_envelope.py"
assert helper["path"] == helper_path.as_posix()
assert helper_path.is_file() and not helper_path.is_symlink()
assert helper_path.stat().st_size == helper["bytes"] and digest(helper_path) == helper["sha256"]
