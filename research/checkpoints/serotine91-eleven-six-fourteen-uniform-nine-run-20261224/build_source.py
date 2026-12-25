#!/usr/bin/env python3
"""Reproduce source, batched full3 audit, and endpoint metadata. No Lean execution."""
import json
from pathlib import Path
root = Path(__file__).resolve().parent
construction = json.loads((root / "CONSTRUCTION.json").read_text(encoding="utf-8"))
metadata = construction["metadata"]
source = "".join(construction["source_parts"])
examples = metadata["type_examples"]
assert all(example.endswith("\n") for example in examples)
prints = ["#print axioms " + endpoint for endpoint in metadata["endpoints"]]
audit = metadata["audit_header"] + "\n".join(examples) + "\n" + "\n".join(prints) + "\n"
canonical = metadata["audit_header"] + "\n\n".join(example.rstrip() for example in examples) + "\n\n" + "\n".join(prints) + "\n"
assert audit == canonical
(root / construction["source_filename"]).write_bytes(source.encode("utf-8"))
(root / "ImportedAudit.lean.txt").write_bytes(audit.encode("utf-8"))
(root / "ENDPOINTS.json").write_bytes((json.dumps(metadata, ensure_ascii=False, indent=2) + "\n").encode("utf-8"))
