#!/usr/bin/env python3
"""Extract a narrow opening certificate from the existing labelled graph.

This script reads saved origin masks and saved rows only. It never imports or
calls the transition model. The phase15 direct empty-target check is an explicit
Lean proof obligation, not inferred as a proved theorem from refreshed states.
"""

from pathlib import Path
import gzip
import hashlib
import json
import re


OUT = Path(__file__).resolve().parent
ROOT = OUT.parent
OLD = ROOT / "refine5"
SRC = OUT / "sources" / "P196" / "N228ZeroEighteenOpening"
LIMIT = 16
PHASES = 16
EXPECTED_SIZES = [17, 9, 18, 19, 37, 21, 42, 43, 83, 68, 129, 104, 204, 150, 296, 266, 0]
NAMESPACE = "N228ZeroEighteenOpening"
MODULE_PREFIX = "P196." + NAMESPACE
HEADER = """namespace N228ZeroEighteenOpening
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
"""


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def literal(value):
    return json.dumps(value, separators=(",", ":"))


result_path = OLD / "result.json"
result = json.loads(result_path.read_text())
ids = [
    i for i, p in enumerate(result["starts"])
    if p[:4] == [18, 16, 0, 18] and p[4] not in (0, 9)
]
assert len(ids) == 17
assert [result["starts"][i] for i in ids] == [
    [18, 16, 0, 18, e] for e in range(19) if e not in (0, 9)
]
assert all(result["first_failure_phase"][i] == 15 for i in ids)
mask = sum(1 << i for i in ids)
states = []
inputs = {}
for phase in range(PHASES):
    path = OLD / "phases" / f"phase{phase:02}.json.gz"
    raw = path.read_bytes()
    inputs[str(path.relative_to(ROOT))] = hashlib.sha256(raw).hexdigest()
    packet = json.loads(gzip.decompress(raw))
    assert packet["phase"] == phase
    source = sorted(p for p, origins in packet["source_states"] if int(origins, 16) & mask)
    target = sorted(p for p, origins in packet["target_states"] if int(origins, 16) & mask)
    if phase:
        assert states[-1] == source
    else:
        states.append(source)
    states.append(target)

assert [len(s) for s in states] == EXPECTED_SIZES
assert all(len(p) == 5 for frontier in states[:8] for p in frontier)
assert all(len(p) == 4 for frontier in states[8:16] for p in frontier)
assert states[-1] == []

SRC.mkdir(parents=True, exist_ok=True)
ordered = []


def put(name, imports, body, **metadata):
    text = "\n".join("import " + x for x in imports) + "\n\n" + HEADER
    text += "\n" + body + "\nend " + NAMESPACE + "\n"
    path = SRC / (name + ".lean.txt")
    path.write_text(text)
    endpoints = [NAMESPACE + "." + x for x in re.findall(r"^theorem\s+(\w+)", text, re.M)]
    ordered.append({
        "module": MODULE_PREFIX + "." + name,
        "relative_path": str(path.relative_to(OUT)),
        "imports": imports,
        "sha256": sha(path),
        "bytes": path.stat().st_size,
        "endpoints": endpoints,
        **metadata,
    })


data_body = """/-! Seventeen original fifth coefficients other than0 and9, extracted from
the saved origin-labelled graph. Five actual cells are retained through phase6;
phase7 crops to four. The later phase15 check is a direct empty-target guard.
No theorem in this source packet assumes the computed graph is verified. -/
"""
for index, frontier in enumerate(states):
    data_body += f"def S{index:02} : List (List Nat) := {literal(frontier)}\n"
put("Data", ["P196.N152CarrySeparation.ShortRenewalGate", "P196.N76LiteralBridge.PeriodicAdapter"],
    data_body, role="literal_data", frontier_sizes=EXPECTED_SIZES)

for phase in range(PHASES):
    chunk_names = []
    chunk_modules = []
    for start in range(0, len(states[phase]), LIMIT):
        index = start // LIMIT
        name = f"Chunk{phase:02}_{index:02}"
        tag = f"source{phase:02}Chunk{index:02}"
        rows = states[phase][start:start + LIMIT]
        body = f"""def {tag} : List (List Nat) := {literal(rows)}

theorem {tag}_checked :
    stepCheck (tableFrame {phase}) {tag} S{phase+1:02} = true := by
  decide +kernel

#print axioms {tag}_checked
"""
        put(name, [MODULE_PREFIX + ".Data"], body, role="bounded_direct_chunk",
            phase=phase, source_prefix_count=len(rows), saved_row_range=[start, start + len(rows)],
            verification_status="PENDING_LEAN_DIRECT_GUARD" if phase == 15 else "PENDING_LEAN")
        chunk_names.append(tag)
        chunk_modules.append(MODULE_PREFIX + "." + name)

    parts = " ++ ".join(chunk_names + ["[]"])
    body = f"""theorem check{phase:02} :
    stepCheck (tableFrame {phase}) S{phase:02} S{phase+1:02} = true := by
  have hparts : S{phase:02} = {parts} := by rfl
  rw [hparts]
"""
    for tag in chunk_names:
        body += f"  apply N228Head1816.stepCheck_append_checked _ _ _ _ {tag}_checked\n"
    body += f"""  rfl

theorem step{phase:02} (Q Z : List Nat)
    (hp : HasPrefix S{phase:02} Q)
    (hE : Accept (tableFrame {phase}) Q Z) : HasPrefix S{phase+1:02} Z := by
  exact transfer (tableFrame {phase}) S{phase:02} S{phase+1:02} Q Z
    (by decide) (by decide) (by decide) check{phase:02} hp hE

#print axioms check{phase:02}
#print axioms step{phase:02}
"""
    if phase == 15:
        body = "/-! Direct empty-target guard. Successful compilation must establish every\nactual source-prefix carry case directly; no refreshed-state assumption is used. -/\n" + body
    put(f"Phase{phase:02}", ["P196.N228Head1816.SplitCore"] + chunk_modules,
        body, role="symbolic_phase_composition", phase=phase)

body = """theorem root_checked : ∀ e : Fin 19,
    e.val=0 ∨ e.val=9 ∨ [18,16,0,18,e.val] ∈ S00 := by
  decide +kernel

/-- The same16 actual opening edges transport the retained prefix.
The final step uses its separately stated direct empty-target certificate. -/
theorem no_forbidden_opening (Q : Nat → List Nat)
    (hp : HasPrefix S00 (Q 0))
    (hE : ∀ i, i<16 → Accept (tableFrame i) (Q i) (Q (i+1))) : False := by
"""
previous = "hp"
for phase in range(PHASES):
    name = f"p{phase+1:02}"
    body += f"  have {name} := step{phase:02} (Q {phase}) (Q {phase+1}) {previous} (hE {phase} (by decide))\n"
    previous = name
body += """  obtain ⟨P,hP,_,_⟩ := p16
  exact List.not_mem_nil hP

theorem literal_zero_eighteen_fifth_zero_or_nine (Q : Nat → List Nat)
    (e : Nat) (T : List Nat)
    (hroot : Q 0 = [18,16,0,18,e] ++ T)
    (hE : ∀ i, i<16 → Accept (tableFrame i) (Q i) (Q (i+1))) : e=0 ∨ e=9 := by
  by_cases hgood : e=0 ∨ e=9
  · exact hgood
  · have he : e≤18 := (hE 0 (by decide)).1 e (by rw [hroot]; simp)
    have hm := root_checked ⟨e,by omega⟩
    have hmem : [18,16,0,18,e] ∈ S00 := by
      rcases hm with h0 | h9 | hmem
      · exact False.elim (hgood (Or.inl h0))
      · exact False.elim (hgood (Or.inr h9))
      · exact hmem
    exact False.elim (no_forbidden_opening Q ⟨[18,16,0,18,e],hmem,T,hroot⟩ hE)

/-- Original First228 at any of its three independent roots.
The fifth cell is already present in hroot; no extra width premise is required. -/
theorem first228_zero_eighteen_fifth_zero_or_nine (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (e : Nat) (T : List Nat)
    (hroot : Q (76*k.val) = [18,16,0,18,e] ++ T) : e=0 ∨ e=9 := by
  have hl := (literal_first228_iff_original Q).mpr h
  have hk := k.isLt
  apply literal_zero_eighteen_fifth_zero_or_nine (fun i => Q (76*k.val+i)) e T
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i<228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228=76*k.val+(i+1) := by omega
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using hl (76*k.val+i) ht

#print axioms root_checked
#print axioms no_forbidden_opening
#print axioms literal_zero_eighteen_fifth_zero_or_nine
#print axioms first228_zero_eighteen_fifth_zero_or_nine
"""
put("Opening", [MODULE_PREFIX + f".Phase{phase:02}" for phase in range(PHASES)],
    body, role="original_First228_composition")

certificate_path = OUT / "extracted_certificate.json"
certificate_path.write_text(json.dumps({
    "status": "SAVED_GRAPH_EXTRACTION_PENDING_LEAN",
    "origin_indices": ids,
    "origin_prefixes": [result["starts"][i] for i in ids],
    "states": states,
}, indent=2) + "\n")
helper = ROOT / "forward-split/sources/P196/N228Head1816/SplitCore.lean.txt"
assert "Bool.and_eq_true_iff.mpr" in helper.read_text()
manifest = {
    "status": "UNCOMPILED_SOURCE_ONLY",
    "scope": "Original root18,16,0,18: fifth coefficient must be0 or9, conditional on successful Lean verification of this exact source packet.",
    "origin_indices": ids,
    "origin_prefixes": [result["starts"][i] for i in ids],
    "source_result_sha256": sha(result_path),
    "phase_input_sha256": inputs,
    "extracted_frontier_sizes": EXPECTED_SIZES,
    "extracted_certificate_sha256": sha(certificate_path),
    "generator_sha256": sha(Path(__file__)),
    "required_helper": {"module": "P196.N228Head1816.SplitCore", "sha256": sha(helper),
                        "theorem": "N228Head1816.stepCheck_append_checked"},
    "maximum_literal_prefixes_per_chunk": LIMIT,
    "phase15_obligation": {
        "status": "PENDING_LEAN_DIRECT_EMPTY_TARGET_GUARD",
        "statement": "stepCheck (tableFrame 15) S15 S16 = true",
        "S15_prefix_count": len(states[15]),
        "S15_prefix_length": 4,
        "S16": [],
        "refreshed_state_assumption": False,
    },
    "explicit_width_hypothesis": False,
    "new_searches": 0,
    "new_transition_evaluations": 0,
    "native_invocations": 0,
    "ordered_targets": ordered,
}
(OUT / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps({
    "manifest_sha256": sha(OUT / "manifest.json"),
    "module_count": len(ordered),
    "chunk_count": sum(x["role"] == "bounded_direct_chunk" for x in ordered),
    "public_theorem_count": sum(len(x["endpoints"]) for x in ordered),
    "frontier_sizes": EXPECTED_SIZES,
    "phase15_status": manifest["phase15_obligation"]["status"],
}))
