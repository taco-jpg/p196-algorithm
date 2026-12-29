# Insert after the ordinary caller/public-file preflight and before any native gate.
# root, pinfile, c, digest, hashlib, json and os are supplied by that preflight.
envelope_path = root / "CALLER_ENVELOPE.json"
assert envelope_path.is_file() and not envelope_path.is_symlink()
assert 0 < envelope_path.stat().st_size <= 8 * 1024**2
assert digest(envelope_path) == os.environ["CALLER_ENVELOPE_SHA256"]
envelope = json.loads(envelope_path.read_text())
assert envelope["schema"] == "p196.exact-publication-caller-envelope.v1"
assert envelope["status"] == "BOUND_EXACT_ORIGINAL36_REQUIRED9_LATE_SEVEN_SOURCE02_CALLER"
assert envelope["native_guard"] == "query22_original36_required9_late_seven_source02_native01"
assert envelope["inventory_blob"] == "07c3cd169c72883c1f3c05a84335e7a6d1d41e18"
assert envelope["branch"] == c["branch"] == os.environ["GITHUB_REF_NAME"]
assert envelope["repository_path"] == envelope_path.as_posix()
assert envelope_path.as_posix() not in c["public_files"]
order = c["target_order"]
assert order == envelope["target_order"] and len(order) == len(set(order)) == 9
assert hashlib.sha256(json.dumps(order, separators=(",", ":")).encode()).hexdigest() == "8ec4ebe9a0039df768af43d79e62f64605e990e85178feaeda113fdd14ffe133"
assert set(c["targets"]) == set(order)
assert sum(len(c["targets"][n]["endpoints"]) for n in order) == envelope["endpoint_audit_count"] == 11
raw = pinfile.read_bytes()
declared = envelope["source_pins"]
assert declared["file"] == "source_pins.json" and type(declared["bytes"]) is int
assert 0 < len(raw) == declared["bytes"] <= 32 * 1024**2
assert hashlib.sha256(raw).hexdigest() == declared["sha256"] == os.environ["PINS_SHA256"]
assert hashlib.sha1(("blob " + str(len(raw)) + "\0").encode() + raw).hexdigest() == declared["blob"]
helper = c["publication_helper"]
assert all(helper[k] == envelope["publication_helper"][k] for k in ("blob", "sha256", "bytes"))
helper_path = root / "accepted_object_publication9_envelope.py"
assert helper["path"] == helper_path.as_posix()
assert helper_path.is_file() and not helper_path.is_symlink()
assert helper_path.stat().st_size == helper["bytes"] and digest(helper_path) == helper["sha256"]
