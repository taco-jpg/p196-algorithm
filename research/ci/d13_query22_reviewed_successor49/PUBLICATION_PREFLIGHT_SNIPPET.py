# Insert after the ordinary caller/public-file preflight and before any native gate.
# root, pinfile, c, digest, hashlib, json and os are supplied by that preflight.
envelope_path = root / "CALLER_ENVELOPE.json"
assert envelope_path.is_file() and not envelope_path.is_symlink()
assert 0 < envelope_path.stat().st_size <= 8 * 1024**2
assert digest(envelope_path) == os.environ["CALLER_ENVELOPE_SHA256"]
envelope = json.loads(envelope_path.read_text())
assert envelope["schema"] == "p196.exact-publication-caller-envelope.v1"
assert envelope["status"] == "BOUND_EXACT_FROZEN49_CALLER"
assert envelope["native_guard"] == "query22_reviewed_successor49_native01"
assert envelope["inventory_blob"] == "14d521957eb95514f79b5ed8c4b616a38fc0ca52"
assert envelope["branch"] == c["branch"] == os.environ["GITHUB_REF_NAME"]
assert envelope["repository_path"] == envelope_path.as_posix()
assert envelope_path.as_posix() not in c["public_files"]
order = c["target_order"]
assert order == envelope["target_order"] and len(order) == len(set(order)) == 49
assert hashlib.sha256(json.dumps(order, separators=(",", ":")).encode()).hexdigest() == "f687bc639748e564b2fe7e7c403ab08424d510ba4887a24384726835e1352708"
assert set(c["targets"]) == set(order)
assert sum(len(c["targets"][n]["endpoints"]) for n in order) == envelope["endpoint_audit_count"] == 92
raw = pinfile.read_bytes()
declared = envelope["source_pins"]
assert declared["file"] == "source_pins.json" and type(declared["bytes"]) is int
assert 0 < len(raw) == declared["bytes"] <= 32 * 1024**2
assert hashlib.sha256(raw).hexdigest() == declared["sha256"] == os.environ["PINS_SHA256"]
assert hashlib.sha1(("blob " + str(len(raw)) + "\0").encode() + raw).hexdigest() == declared["blob"]
helper = c["publication_helper"]
assert all(helper[k] == envelope["publication_helper"][k] for k in ("blob", "sha256", "bytes"))
helper_path = root / "accepted_object_publication49_envelope.py"
assert helper["path"] == helper_path.as_posix()
assert helper_path.is_file() and not helper_path.is_symlink()
assert helper_path.stat().st_size == helper["bytes"] and digest(helper_path) == helper["sha256"]
