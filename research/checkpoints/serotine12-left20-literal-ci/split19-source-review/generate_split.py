#!/usr/bin/env python3
"""Generate source-only fixed-coefficient Lean certificate modules.

This generator performs no Lean invocation or trajectory evaluation.
Every emitted case keeps the original predicate, horizon228 and76 phases.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path


PREFIX = "P196.NeutralNineBoundaryClock.NineteenLiteral"
NS = "NeutralNineBoundaryClock.NineteenLiteral"
ORIGINAL_CERTIFICATE_SHA = "12824a27e02b89bd22e965f54530c138549c217e3c4fe29bbc313ff863ad307a"
UNCHANGED = {
    "Domain": "2e663c3107565985b4c5e0f545705ca56a93a908282e2c91d01b070888ab75fd",
    "Actual": "d177be8ba5e14b2854f47da7a7bc13f0d9d39e9746a4a38b9b986e3df5b67fa0",
    "Exclusion": "7ffee9ad6049624ee925d6cad80b20e027a4c2ec1572c2bed1e9a51f8487e926",
}


def sha(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def case_name(x: int) -> str:
    return f"case{x:02d}_follows_228_eq_false"


def case_source(x: int) -> str:
    name = case_name(x)
    return f"""import {PREFIX}.Domain

/-! Fixed coefficient{x}: all76 original phases, unchanged horizon228.
Source-only candidate until strict build, official replay and axiom audit.
This module performs one bounded finite kernel decision independently. -/
namespace {NS}

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Every original phase rejects this exact nineteen-tail literal row. -/
theorem {name} :
    ∀ t : Fin 76,
      originalFollows 228 t.val ({x} :: List.replicate 19 9) = false := by
  decide +kernel

#print axioms {name}

end {NS}
"""


def certificate_source() -> str:
    imports = "\n".join(f"import {PREFIX}.Case{x:02d}" for x in range(19))
    alternatives = " ∨ ".join(f"x = {x}" for x in range(19))
    patterns = " | ".join("rfl" for _ in range(19))
    branches = "\n".join(f"  · exact {case_name(x)} ⟨t,ht⟩" for x in range(19))
    return f"""{imports}

/-! Symbolic assembly of19 fixed-coefficient kernel certificates.
The complete original1444-start domain and horizon228 are unchanged.
Numerical proof work is confined to separate Case00..Case18 modules.
All files remain unaccepted until the complete native gate succeeds. -/
namespace {NS}

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem rejects_by_coefficient (x t : Nat)
    (hx : x < 19) (ht : t < 76) :
    originalFollows 228 t (x :: List.replicate 19 9) = false := by
  have hcases : {alternatives} := by omega
  rcases hcases with {patterns}
{branches}

/-- Assemble all19 coefficient cases into the unchanged complete domain.
This proof does not repeat their trajectory decisions. -/
theorem survivors_eq_nil : survivors = [] := by
  unfold survivors
  apply List.filter_eq_nil_iff.mpr
  intro xt hstart hsurvive
  obtain ⟨x,hx,hrest⟩ := List.mem_flatMap.mp hstart
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hrest
  have hreject := rejects_by_coefficient x t
    (List.mem_range.mp hx) (List.mem_range.mp ht)
  change originalFollows 228 t (x :: List.replicate 19 9) = true at hsurvive
  rw [hreject] at hsurvive
  cases hsurvive

/-- Direct form of the certificate for the original accepted predicate. -/
theorem follows_228_eq_false (x t : Nat) (hx : x < 19) (ht : t < 76) :
    originalFollows 228 t (x :: List.replicate 19 9) = false :=
  rejects_of_survivors_nil survivors_eq_nil x t hx ht

#print axioms survivors_eq_nil
#print axioms follows_228_eq_false

end {NS}
"""


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-root", type=Path, required=True)
    parser.add_argument("--evidence-dir", type=Path, required=True)
    args = parser.parse_args()
    source_dir = args.source_root / "P196/NeutralNineBoundaryClock/NineteenLiteral"
    evidence_dir = args.evidence_dir
    evidence_dir.mkdir(parents=True, exist_ok=True)
    frozen = evidence_dir / "source"
    frozen.mkdir(exist_ok=True)
    for name, expected in UNCHANGED.items():
        actual = sha((source_dir / f"{name}.lean").read_bytes())
        if actual != expected:
            raise SystemExit(f"Unexpected {name} source hash: {actual}")
    cert_path = source_dir / "Certificate.lean"
    original = cert_path.read_bytes()
    symbolic = certificate_source().encode()
    if sha(original) not in {ORIGINAL_CERTIFICATE_SHA, sha(symbolic)}:
        raise SystemExit("Certificate changed outside the authorized original/symbolic pair")
    if sha(original) == ORIGINAL_CERTIFICATE_SHA:
        failed = evidence_dir / "monolithic-failed"
        failed.mkdir(exist_ok=True)
        (failed / "Certificate.lean.txt").write_bytes(original)
    generated: dict[str, bytes] = {}
    for x in range(19):
        name = f"Case{x:02d}"
        data = case_source(x).encode()
        path = source_dir / f"{name}.lean"
        if path.exists() and path.read_bytes() != data:
            raise SystemExit(f"Refusing to overwrite divergent {name}")
        generated[name] = data
    generated["Certificate"] = symbolic
    for name, raw in generated.items():
        (source_dir / f"{name}.lean").write_bytes(raw)
        (frozen / f"{name}.lean.txt").write_bytes(raw)
    (frozen / "Exclusion.lean.txt").write_bytes((source_dir / "Exclusion.lean").read_bytes())
    for name, expected in UNCHANGED.items():
        assert sha((source_dir / f"{name}.lean").read_bytes()) == expected
    endpoints = {f"{NS}.{case_name(x)}": f"{PREFIX}.Case{x:02d}" for x in range(19)}
    for name in ("survivors_eq_nil", "follows_228_eq_false"):
        endpoints[f"{NS}.{name}"] = f"{PREFIX}.Certificate"
    for name in ("no_literal_row", "tail_at_most_eighteen", "predecessor_ne_none"):
        endpoints[f"{NS}.{name}"] = f"{PREFIX}.Exclusion"
    modules = [f"{PREFIX}.Case{x:02d}" for x in range(19)] + [f"{PREFIX}.Certificate", f"{PREFIX}.Exclusion"]
    key = "NeutralNineNineteenLiteralCertificate"
    registry = {key: {
        "id": key,
        "title": "Original nineteen-tail split certificate and physical exclusion",
        "scope": "Nineteen fixed-coefficient decisions, symbolic complete-domain assembly, and unchanged physical consumers. Source-only until the original strict build, replay, and axiom gate passes.",
        "roots": modules,
        "modules": modules,
        "endpoints": list(endpoints),
        "endpoint_modules": endpoints,
    }}
    (evidence_dir / "registry-fragment.json").write_text(json.dumps(registry, indent=2) + "\n")
    entries = {}
    for name in [f"Case{x:02d}" for x in range(19)] + ["Certificate", "Exclusion"]:
        path = source_dir / f"{name}.lean"
        entries[f"{PREFIX}.{name}"] = {"path": str(path), "source_sha256": sha(path.read_bytes()), "bytes": path.stat().st_size}
    manifest = {
        "status": "SOURCE_ONLY_UNELABORATED",
        "native_invocations": 0,
        "trajectory_evaluations": 0,
        "failed_run_id": 51651576541,
        "failed_job_id": 159659269985,
        "failed_source_commit": "5ba14339a654cd9d65ab014ab88abe692dac0640",
        "failed_original_certificate_sha256": ORIGINAL_CERTIFICATE_SHA,
        "failed_build_status": "INTERNAL PANIC: out of memory; no Certificate or Exclusion object; no kernel replay or axiom audit",
        "unchanged_process_memory_limit_bytes": 8589934592,
        "coefficient_values": list(range(19)),
        "phases_per_case": 76,
        "trajectory_horizon": 228,
        "source_word": "x :: List.replicate 19 9",
        "original_predicate": f"{NS}.originalFollows",
        "module_count": len(modules),
        "endpoint_count": len(endpoints),
        "unchanged_dependencies": UNCHANGED,
        "modules": entries,
    }
    (evidence_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps({"module_count": len(modules), "endpoint_count": len(endpoints), "certificate_sha256": sha(symbolic), "native_invocations": 0}))


if __name__ == "__main__":
    main()
