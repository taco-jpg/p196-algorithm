#!/usr/bin/env python3
"""Verify insertion-only classifier diagnostics. No Lean or provider invocation."""
from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ORIGINAL_SHA = "42c4d31cab2e4c941e5df5eeb53bf6867f07185c76a4a6ba3ddf7922ff167287"
INSTRUMENTED_SHA = "e36b3756b404804c21df9acbe1a6e616d3d9fb0d7665cc9659a87bae8b0cb023"
AUDIT_SHA = "a1ca9af6a946741cb2235cbd8b2e799fdfbdc48c1c4c1be8a6a5a108e91cb0cc"
SMOKE_SHA = "f2052bc5ee27af5c3bf225a8d75603fd26509c436ab2e5412745b44e1b6370b1"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def pin(data):
    return {"bytes": len(data), "sha256": sha(data),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def checked(path, expected):
    path = Path(path)
    assert path.is_file() and not path.is_symlink(), str(path)
    data = path.read_bytes()
    assert sha(data) == expected, str(path)
    return data

def verify():
    original = checked(HERE / "original/OuterElevenNineFourthColumnClassifier.lean.txt", ORIGINAL_SHA)
    instrumented = checked(HERE / "sources/OuterElevenNineFourthColumnClassifier.diagnostic.lean.txt", INSTRUMENTED_SHA)
    audit = checked(HERE / "original/ImportedAudit.lean.txt", AUDIT_SHA)
    smoke = checked(HERE / "sources/MarkerCalibration.lean.txt", SMOKE_SHA)
    mapping = json.loads((HERE / "DECLARATION_MAP_AND_INSERTIONS.json").read_text())
    assert mapping["original_source"] == pin(original)
    assert mapping["instrumented_source"] == pin(instrumented)
    assert mapping["original_declaration_count"] == 334
    assert mapping["axiom_query_count"] == 1
    assert mapping["boundary_count"] == 337
    assert len(mapping["decls"]) == 335
    assert len(mapping["insertions"]) == 337
    chunks = []
    cursor = 0
    current_offset = 0
    inverse = []
    for insertion in mapping["insertions"]:
        offset = insertion["original_byte_offset"]
        text = insertion["text"].encode("utf-8")
        assert type(offset) is int and cursor <= offset <= len(original)
        assert pin(text) == insertion["text_pin"]
        chunks.append(original[cursor:offset])
        current_offset += offset - cursor
        inverse.append((current_offset, text))
        chunks.append(text)
        current_offset += len(text)
        cursor = offset
    chunks.append(original[cursor:])
    assert b"".join(chunks) == instrumented, "whole forward reconstruction"
    stripped = instrumented
    for offset, text in reversed(inverse):
        assert stripped[offset:offset + len(text)] == text
        stripped = stripped[:offset] + stripped[offset + len(text):]
    assert stripped == original, "whole inverse reconstruction"
    text = original.decode("utf-8")
    declarations = re.findall(r"^(?:private )?(theorem|def|inductive|structure)\s+([A-Za-z0-9_]+)", text, re.M)
    assert len(declarations) == 334
    assert declarations == [(d["kind"], d["name"]) for d in mapping["decls"][:-1]]
    assert mapping["decls"][-1]["kind"] == "axiom_query"
    assert mapping["decls"][-1]["name"] == "#print axioms candidate_support"
    assert all(d["id"] == str(i).zfill(3) for i, d in enumerate(mapping["decls"]))
    for d in mapping["decls"]:
        assert text[:d["declaration_char_offset"]].count("\n") + 1 == d["line"]
    # Current source has these exact proof options; the instrumenter changes none.
    for option in ("set_option autoImplicit false", "set_option Elab.async false",
                   "set_option maxRecDepth 100000", "set_option maxHeartbeats 16000000"):
        assert original.count(option.encode()) == instrumented.count(option.encode()) == 1
    assert instrumented.count(b"#eval r95DagDiagnosticMarker ") == 337
    assert b"private def r95DagDiagnosticMarker " not in original
    assert instrumented.count(b"private def r95DagDiagnosticMarker ") == 1
    assert original.split(b"/-!", 1)[0] == instrumented.split(b"/- Diagnostic-only", 1)[0].rstrip() + b"\n\n"
    return {"status": "INSTRUMENTATION_STATIC_CHECKS_PASS",
            "original": pin(original), "instrumented": pin(instrumented),
            "audit": pin(audit), "marker_calibration": pin(smoke),
            "whole_forward_exact": True, "whole_inverse_exact": True,
            "original_declarations_verbatim": 334, "new_mathematical_declarations": 0,
            "boundary_count": 337, "new_native_calls": 0, "accepted_modules": []}

if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
