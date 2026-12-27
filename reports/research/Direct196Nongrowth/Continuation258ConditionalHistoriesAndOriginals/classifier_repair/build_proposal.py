#!/usr/bin/env python3
"""DATA-only reconstruction of a scoped classifier proof proposal. No Lean execution."""
from __future__ import annotations

import argparse
import difflib
import hashlib
import json
import re
from pathlib import Path

MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapNongrowingSpatialSevenNineTenIncoming"
THEOREM = "nongrowing_spatial_seven_nine_ten_predecessors"
ORIGINAL_SOURCE = "8365a45421f3f4a6541142c290f9c481a202d458"
DONOR_SOURCE = "16e3f8085ab69721ce82af089fa87f31c7fc8fd4"
ORIGINAL_AUDIT = "a950288f604f1985e57e0dfbf9a7ebf030f76125"
ROWS = [
    ([3, 9, 15], [0, 0, 0, 1], [0, 1, 1, 0]),
    ([3, 14, 14], [0, 0, 1, 1], [0, 1, 1, 1]),
    ([13, 14, 4], [0, 1, 1, 0], [1, 1, 0, 1]),
    ([3, 4, 15], [1, 0, 0, 1], [0, 0, 1, 0]),
    ([13, 4, 5], [1, 1, 0, 0], [1, 0, 0, 0]),
    ([13, 9, 4], [1, 1, 1, 0], [1, 0, 0, 1]),
]
VARIABLES = ["x0", "x1", "x2", "l0", "l1", "l2", "l3", "b0", "b1", "b2", "b3"]
FACTS = {v: "h" + v.upper() for v in VARIABLES}


def dump(obj):
    return json.dumps(obj, indent=2, ensure_ascii=False) + "\n"


def pin(text):
    body = text.encode("utf-8")
    return {
        "bytes": len(body),
        "sha256": hashlib.sha256(body).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest(),
    }


def header(source):
    marker = "theorem " + THEOREM + "\n"
    start = source.index(marker)
    return source[start:source.index(" := by\n", start)]


def declaration(source, name):
    marker = "private theorem " + name + "\n"
    start = source.index(marker)
    candidates = [p for token in ("\nprivate theorem ", "\ntheorem ", "\nend ")
                  if (p := source.find(token, start + len(marker))) != -1]
    return source[start:min(candidates)].rstrip("\n") + "\n"


def leaf(row_number, known, indent):
    values = dict(zip(VARIABLES, sum((list(x) for x in ROWS[row_number]), [])))
    unknown = [v for v in VARIABLES if v not in known]
    state = " ∧ ".join(f"{v} = {values[v]}" for v in unknown)
    facts = {**FACTS, **known}
    inner = "⟨" + ",\n  ".join(
        "by simp only [" + ",".join(facts[v] for v in group) + "]"
        for group in (VARIABLES[:3], VARIABLES[3:7], VARIABLES[7:])
    ) + "⟩"
    if row_number != 5:
        inner = "Or.inl (" + inner + ")"
    for _ in range(row_number):
        inner = "Or.inr (" + inner + ")"
    lines = [
        "have hState : " + state + " := by omega",
        "obtain ⟨" + ",".join(FACTS[v] for v in unknown) + "⟩ := hState",
        "exact " + inner,
    ]
    return "\n".join(" " * indent + line for block in lines for line in block.splitlines()) + "\n"


def join_helper(public_header):
    goal = public_header.split(" :\n", 1)[1]
    atoms = {
        "q i": "x0", "q (i+1)": "x1", "q (i+2)": "x2",
        "carry q i": "l0", "carry q (i+1)": "l1", "carry q (i+2)": "l2", "carry q (i+3)": "l3",
        "carry q (L-i)": "b0", "carry q (L-(i+1))": "b1", "carry q (L-(i+2))": "b2", "carry q (L-(i+3))": "b3",
    }
    for old in sorted(atoms, key=len, reverse=True):
        goal = goal.replace(old, atoms[old])
    assert "carry" not in goal and "q " not in goal
    text = """private theorem six_rows_from_cell_profiles
    (x0 x1 x2 l0 l1 l2 l3 b0 b1 b2 b3 : Nat)
    (hB0Bound : b0≤1)
    (hSeven : l0+b1=1 ∧ l1=b0 ∧ x0=3+10*b0)
    (hNine : l1+b2=1 ∧
      ((x1=4+10*b1 ∧ l2=b1) ∨ (x1=9 ∧ l2=l1 ∧ b1=b2)))
    (hTen : b3=l2 ∧ l3=b2 ∧ x2+l2=5+10*b2) :
""" + goal + """ := by
  rcases hSeven with ⟨hSevenOpposite,hSevenCarry,hSevenValue⟩
  rcases hNine with ⟨hNineOpposite,hNineCases⟩
  rcases hTen with ⟨hTenEqual,hTenCarry,hTenValue⟩
  have hB0Cases : b0=0 ∨ b0=1 := by omega
  rcases hNineCases with ⟨hNineValue,hNineCarry⟩ | ⟨hNineValue,hNineCarry,hNineBack⟩
  · have hB1Cases : b1=0 ∨ b1=1 := by omega
    rcases hB0Cases with hB0Zero | hB0One
    · rcases hB1Cases with hB1Zero | hB1One
"""
    # The four normal rows are reached by the actual b0,b1 bits, in order 00,01,10,11.
    for row, known, depth in [
        (3, {"b0": "hB0Zero", "b1": "hB1Zero"}, 6),
        (1, {"b0": "hB0Zero", "b1": "hB1One"}, 6),
    ]:
        part = leaf(row, known, depth + 2)
        text += " " * depth + "· " + part[depth + 2:] 
    text += "    · rcases hB1Cases with hB1Zero | hB1One\n"
    for row, known in [
        (4, {"b0": "hB0One", "b1": "hB1Zero"}),
        (2, {"b0": "hB0One", "b1": "hB1One"}),
    ]:
        part = leaf(row, known, 8)
        text += "      · " + part[8:]
    text += "  · rcases hB0Cases with hB0Zero | hB0One\n"
    for row, known in [
        (0, {"b0": "hB0Zero", "x1": "hNineValue"}),
        (5, {"b0": "hB0One", "x1": "hNineValue"}),
    ]:
        part = leaf(row, known, 6)
        text += "    · " + part[6:]
    return text


PUBLIC_TAIL = """  have hAtSeven := seven_column (q i) (carry q i) (carry q (L-(i+1)))
    (carry q (i+1)) (carry q (L-i)) bQ0 bL0 bH1 hLow1 hHigh0 hEmit0
  have hAtNine := nine_column (q (i+1)) (carry q (i+1)) (carry q (L-(i+2)))
    (carry q (i+2)) (carry q (L-(i+1))) bQ1 bL1 bH2 hLow2 hHigh1 hEmit1
  have hAtTen := ten_column (q (i+2)) (carry q (i+2)) (carry q (L-(i+3)))
    (carry q (i+3)) (carry q (L-(i+2))) bL2 bH3 hLow3 hHigh2 hEmit2
  exact six_rows_from_cell_profiles
    (q i) (q (i+1)) (q (i+2))
    (carry q i) (carry q (i+1)) (carry q (i+2)) (carry q (i+3))
    (carry q (L-i)) (carry q (L-(i+1))) (carry q (L-(i+2))) (carry q (L-(i+3)))
    bH0 hAtSeven hAtNine hAtTen
"""


def build(inputs, out):
    files = inputs["files"]
    original = files["history/Original.lean.txt"]["content"]
    audit = files["ImportedAudit.lean.txt"]["content"]
    donor = files["context/ReviewedPreimage.lean.txt"]["content"]
    metadata = json.loads(files["history/OriginalEndpoints.json"]["content"])
    checks = []
    def check(name, condition, evidence=None):
        record = {"name": name, "passed": bool(condition)}
        if evidence is not None:
            record["evidence"] = evidence
        checks.append(record)
        if not condition:
            raise AssertionError(name)
    for path, record in files.items():
        check("exact input: " + path, pin(record["content"]) == record["pin"], record["pin"])
    check("original source immutable identity", pin(original)["git_blob"] == ORIGINAL_SOURCE)
    check("donor source immutable identity", pin(donor)["git_blob"] == DONOR_SOURCE)
    check("audit immutable identity", pin(audit)["git_blob"] == ORIGINAL_AUDIT)
    public_header = header(original)
    check("complete original full9 metadata", public_header == metadata["endpoints"][0]["complete_public_header"])
    check("audit is original complete endpoint audit", audit == metadata["endpoints"][0]["complete_literal_audit"])
    original_arrays = [list(map(int, row.split(","))) for row in re.findall(r"=\s*\[([0-9,]+)\]", public_header)]
    check("original header has eighteen literal output arrays", len(original_arrays) == 18)
    for row_number, row in enumerate(ROWS):
        check(f"literal original output row {row_number+1}", original_arrays[3*row_number:3*row_number+3] == [list(v) for v in row])
    copied = {name: declaration(donor, name) for name in ("seven_column", "nine_column", "ten_column")}
    join = join_helper(public_header)
    insertion = "\n" + "\n".join(copied.values()) + "\n" + join + "\n"
    tail_start = original.index("  have hLowCases : carry q i = 0 ∨ carry q i = 1 := by omega\n")
    tail_end = original.index("\n#print axioms " + THEOREM, tail_start)
    old_tail = original[tail_start:tail_end]
    operations = [
        {"name": "private column proofs and quotient-free join", "before": "\ntheorem " + THEOREM + "\n", "after": insertion + "\ntheorem " + THEOREM + "\n"},
        {"name": "remove coefficient bound unused by scoped profiles", "before": "  have bQ2 := hq.2.2.1 (i+2) (by omega)\n", "after": ""},
        {"name": "remove final low carry bound unused by scoped profiles", "before": "  have bL3 := carry_bounded q L hq.2.2.1 (i+3) (by omega)\n", "after": ""},
        {"name": "replace six large-context omega states with exact profile composition", "before": old_tail, "after": PUBLIC_TAIL},
    ]
    source = original
    for op in operations:
        check("unique forward span: " + op["name"], source.count(op["before"]) == 1)
        source = source.replace(op["before"], op["after"], 1)
    # Use exact byte offsets for inverse insertions whose replacement is empty.
    forward = original
    offset_ops = []
    for op in operations:
        offset = forward.index(op["before"])
        offset_ops.append({**op, "character_offset_in_preimage": offset})
        forward = forward[:offset] + op["after"] + forward[offset + len(op["before"]):]
    check("two construction routes coincide", source == forward)
    inverse = source
    for op in reversed(offset_ops):
        offset = op["character_offset_in_preimage"]
        check("inverse span: " + op["name"], inverse[offset:offset + len(op["after"])] == op["after"])
        inverse = inverse[:offset] + op["before"] + inverse[offset + len(op["after"]):]
    check("complete source inverse", inverse == original)
    check("public full9 header byte-identical", header(source) == public_header)
    check("exact original private balance body", declaration(source, "same_nongrowing_cell_balance") == declaration(original, "same_nongrowing_cell_balance"))
    for name, body in copied.items():
        check("literal reviewed helper: " + name, declaration(source, name) == body, pin(body))
    for name in ("autoImplicit false", "Elab.async false", "maxRecDepth 100000", "maxHeartbeats 4000000"):
        check("unchanged option: " + name, source.count("set_option " + name) == original.count("set_option " + name) == 1)
    imports = re.findall(r"^import (.+)$", source, re.M)
    check("only exact Foundation import", imports == ["P196.Foundations.LychrelDigitSums"])
    check("one public theorem", re.findall(r"^theorem (\S+)", source, re.M) == [THEOREM])
    check("no holes or custom axioms", re.search(r"\b(sorry|admit|native_decide)\b|^axiom ", source, re.M) is None)
    check("no broad normalization in added join", all(s not in join for s in ("simp_all", "simp [", " / ", "carry ", "Admissible", "nextColumns")))
    check("no omega in public composition tail", "omega" not in PUBLIC_TAIL)
    check("six deterministic join leaves", join.count("have hState :") == 6)
    check("old six large-context leaves removed", source.count("have hState :") == 6 and "  have hLowCases : carry q i" not in source)
    check("fixed scalar-only join parameters", "(x0 x1 x2 l0 l1 l2 l3 b0 b1 b2 b3 : Nat)" in join)
    for k, (values, low, high) in enumerate(ROWS):
        for c, output in enumerate((7, 9, 10)):
            check(f"supplied row {k+1} cell {c} low equation", low[c+1] == (values[c] + low[c]) // 10)
            check(f"supplied row {k+1} cell {c} reflected equation", high[c] == (values[c] + high[c+1]) // 10)
            check(f"supplied row {k+1} cell {c} emission equation", output + 10*(low[c+1]+high[c]) == 2*values[c]+low[c]+high[c+1])
        check(f"supplied row {k+1} coefficient bounds", all(0 <= x <= 18 for x in values))
        check(f"supplied row {k+1} actual carry bits", all(x in (0, 1) for x in low + high))
        check(f"supplied row {k+1} seven profile", low[0]+high[1] == 1 and low[1] == high[0] and values[0] == 3+10*high[0])
        normal = values[1] == 4+10*high[1] and low[2] == high[1]
        wrap = values[1] == 9 and low[2] == low[1] and high[1] == high[2]
        check(f"supplied row {k+1} nine profile", low[1]+high[2] == 1 and (normal or wrap))
        check(f"supplied row {k+1} ten profile", high[3] == low[2] and low[3] == high[2] and values[2]+low[2] == 5+10*high[2])
    result = json.loads(files["history/RESULT.json"]["content"])
    receipt = json.loads(files["history/compile.json"]["content"])
    log = files["history/compile.log"]["content"]
    check("failed original one compile only", result["native_processes"] == 1 and len(result["stages"]) == 1 and result["stages"][0] == receipt)
    check("failed original exit minus nine", receipt["exit_code"] == -9 and receipt["status"] == "FAIL")
    check("failed original empty exact log", log == "" and receipt["log_sha256"] == pin(log)["sha256"])
    check("failed original zero acceptance credit", result["acceptance_credit"] == 0 and result["axioms"] is None and result["old_native"] == 0)
    check("no original object observed at collection", inputs["original_object_absent_at_collection"] is True)
    check("limits retained in failure provenance", receipt["limits"] == {"memory_bytes": 8589934592, "cpu_seconds": 1200, "wall_seconds": 1200})
    source_pin = pin(source)
    endpoints = json.loads(json.dumps(metadata))
    endpoints["source"] = source_pin
    endpoints["status"] = "PROOF_SCOPE_REPAIR_SOURCE_ONLY_NATIVE_PENDING"
    endpoints["repair"] = {"original_source": pin(original), "original_compile_exit": -9, "cause": "UNKNOWN", "audit_unchanged": True}
    check("all original endpoint records unchanged", endpoints["endpoints"] == metadata["endpoints"])
    findings = [
        "The observed original compile ended with exit -9 and an empty log. No specific declaration or resource failure is established.",
        "The original public proof gives six omega invocations the complete actual row context, six quotient equations and three emission equations.",
        "The proposal copies three reviewed, source-only private column declarations literally through their final line, including their explicit small/nine/large coefficient splits; separator blank lines are regenerated.",
        "The new private join has only eleven natural values, a bit bound, and the quotient-free conclusions of those three column proofs.",
        "Its finite split is exactly four normal carry-bit cases and two middle-nine cases. The six public row order and all eight actual carry entries are unchanged.",
        "The public proof supplies the actual coefficients and carries directly to the helpers and finishes by exact application; no omega remains in the composition tail.",
        "Only two local bounds rendered unused by the new composition were deleted. All original setup equations and the original balance helper remain exact.",
        "The public nine-argument header, sole Foundation import, strict source options, original full audit and axiom query remain unchanged.",
        "The supplied six rows were checked directly at eighteen column instances, with 54 low/reflected/emission equations; this program does not search for new scalar rows or claim global occurrence.",
        "The corroborating eleven-input module is not imported or independently compiled. Its exact private source bodies are provenance, not new native acceptance.",
        "Original source, audit, result, compile receipt, empty log, activation and dependency records are preserved. No native or ref action is performed by this program.",
        "This is an uncompiled performance-oriented proof proposal. Neither a confirmed failure cause nor a successful repair is claimed before Root's new original.",
    ]
    report = {
        "schema": "p196-source-proof-scope-proposal-author-checks-v1",
        "status": "AUTHOR_DATA_PASS_SOURCE_ONLY_NATIVE_PENDING",
        "module": MODULE, "endpoint": THEOREM, "argument_count": 9,
        "checks_passed": len(checks), "checks_failed": 0, "checks": checks,
        "findings_count": len(findings), "findings": findings,
        "original_source": pin(original), "proposed_source": source_pin, "unchanged_audit": pin(audit),
        "public_header": public_header, "rows": ROWS, "new_native_processes": 0,
        "comparison_status": "All byte identities are computed here. Separate remote creation and complete readbacks must be recorded outside this DATA result.",
    }
    repair = {
        "schema": "p196-exact-proof-scope-inverse-v1", "status": "SOURCE_ONLY_UNCOMPILED",
        "original_source": pin(original), "proposed_source": source_pin, "audit": pin(audit),
        "operations": offset_ops, "complete_inverse_exact": True,
        "source_of_three_private_bodies": {"source": pin(donor), "review_blob": "adf655c8b9070c096fbcafba2696cd3d868f7ebe", "review_scope": "231 checks plus 20 findings, source-only"},
        "original_full9_review": "54c239b90dd4d4b9f805207da284441c2fd39b21",
        "failed_original": {"source_owner": result["source_commit"], "activation": result["activation_blob"], "stage": receipt, "cause": "UNKNOWN", "no_replay_or_audit": True, "no_object_credit": True},
        "qualification": "Proof structure proposal only. Full nine-argument public type and all six rows are unchanged. Runtime and resource caps are not modified.",
    }
    endpoints_text = dump(endpoints)
    adapter = {
        "schema": "p196-source-leaf-input-adapter-v1",
        "status": "PROOF_SCOPE_REPAIR_SOURCE_ONLY_NATIVE_PENDING", "module": MODULE,
        "source_path": "SOURCE.lean.txt", "audit_path": "ImportedAudit.lean.txt",
        "source": source_pin, "audit": pin(audit), "endpoints": pin(endpoints_text),
        "full_endpoint_count": 1, "endpoint_argument_counts": [9],
        "imports": imports, "original_source": pin(original), "donor_source": pin(donor),
        "qualification": "Source adapter only. Root must supply current source owner, exact accepted Foundation provider, independent repair review and fresh original activation. No native/ref action is authorized or performed by this file.",
    }
    output = {
        "SOURCE.lean.txt": source, "ImportedAudit.lean.txt": audit,
        "ENDPOINTS.json": endpoints_text, "SOURCE_PACKET.json": dump(adapter),
        "REPAIR.json": dump(repair), "AUTHOR_CHECKS.json": dump(report),
        "SOURCE.diff": "".join(difflib.unified_diff(original.splitlines(True), source.splitlines(True), fromfile="original/ZeroGapNongrowingSpatialSevenNineTenIncoming.lean", tofile="proposal/ZeroGapNongrowingSpatialSevenNineTenIncoming.lean")),
    }
    out.mkdir(parents=True, exist_ok=True)
    for path, body in output.items():
        (out/path).write_bytes(body.encode())
    print(dump({"status": report["status"], "checks": len(checks), "findings": len(findings), "files": {p: pin(t) for p, t in output.items()}}), end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--inputs", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    build(json.loads(args.inputs.read_text()), args.out)
