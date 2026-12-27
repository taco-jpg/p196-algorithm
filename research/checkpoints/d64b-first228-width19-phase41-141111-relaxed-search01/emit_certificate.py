"""Unexecuted generator: a new candidate becomes original-checker Lean obligations.

No SAT claim, Python check, or imported branch theorem substitutes for these
228 kernel checks. This generator never invokes Lean.
"""
from pathlib import Path
import hashlib
import json

CASE_ID = "d64b-first228-width19-phase41-141111-relaxed-search01"
MODULE_ROOT = "P196.N228ConstructionWitness.W19Phase41Prefix141111Relaxed_01"
NAMESPACE = "N228Construction.W19Phase41Prefix141111Relaxed_01"
OPTIONS = [
    "set_option Elab.async false",
    "set_option maxHeartbeats 8000000",
    "set_option maxRecDepth 100000",
]

def pins(data):
    prefix = b"blob " + str(len(data)).encode("ascii") + b"\0"
    return {"bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(prefix + data).hexdigest()}

def emit_certificate(candidate_bytes, checked_report_bytes, output_root):
    candidate = json.loads(candidate_bytes)
    report = json.loads(checked_report_bytes)
    if (candidate.get("case_id") != CASE_ID or report.get("case_id") != CASE_ID
            or report.get("status") != "PASS_PYTHON_CANDIDATE_ONLY_REQUIRES_LEAN"
            or report.get("candidate_sha256") != hashlib.sha256(candidate_bytes).hexdigest()
            or report.get("original_edges_checked") != 228
            or report.get("closing_row_equal") is not True):
        raise ValueError("Candidate/report binding failed")
    words = candidate.get("rows")
    if (not isinstance(words, list) or len(words) != 229 or words[0] != words[228]
            or any(not isinstance(row, list) or len(row) != 19
                   or any(type(v) is not int or not 0 <= v <= 18 for v in row)
                   for row in words)):
        raise ValueError("Candidate shape or closure failed")
    seed_decimal = report.get("ordinary_seed_decimal", "")
    if not isinstance(seed_decimal, str) or not seed_decimal.isascii() or not seed_decimal.isdigit():
        raise ValueError("Missing exact ordinary seed value")
    if int(seed_decimal) <= 0:
        raise ValueError("Seed must be positive")
    root = Path(output_root)
    root.mkdir(parents=True, exist_ok=False)
    outputs = []

    def save(module, text):
        relative = module.replace(".", "/") + ".lean"
        path = root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        data = (text.rstrip() + "\n").encode("utf-8")
        with path.open("xb") as handle:
            handle.write(data)
        outputs.append({"module": module, "path": relative, "pin": pins(data)})

    data_lines = [
        "import P196.N228CycleLift.Assembly",
        "",
        "/-! A concrete candidate only; acceptance is established in the separate edge modules. -/",
        "namespace " + NAMESPACE,
        *OPTIONS,
        "",
        "def words : List (List Nat) := [",
    ]
    for index, word in enumerate(words[:228]):
        suffix = "," if index != 227 else "]"
        data_lines.append("  [" + ", ".join(map(str, word)) + "]" + suffix)
    data_lines.extend([
        "",
        "def Q (t : Nat) : List Nat := words.getD (t % 228) []",
        "def seedValue : Nat := " + seed_decimal,
        "",
        "end " + NAMESPACE,
    ])
    save(MODULE_ROOT + ".Data", "\n".join(data_lines))

    for group in range(19):
        start, stop = 12*group, 12*(group+1)
        lines = [
            "import " + MODULE_ROOT + ".Data",
            "",
            "namespace " + NAMESPACE,
            *OPTIONS,
            "",
        ]
        for phase in range(start, stop):
            lines.extend([
                "private theorem edge_" + str(phase).zfill(3) + " :",
                "    MovingWall.mwedgeOK 10 (N228Construction.edge228 Q "
                + str(phase) + ") = true := by",
                "  decide",
                "",
            ])
        name = "checked_block_" + str(group).zfill(2)
        lines.extend([
            "theorem " + name + " (t : Nat)",
            "    (hlo : " + str(start) + " <= t) (hhi : t < " + str(stop) + ") :",
            "    MovingWall.mwedgeOK 10 (N228Construction.edge228 Q t) = true := by",
            "  have hcases : " + " \u2228 ".join("t = " + str(p) for p in range(start, stop))
            + " := by omega",
            "  rcases hcases with " + " | ".join(["rfl"]*12),
        ])
        for phase in range(start, stop):
            lines.append("  \u00b7 exact edge_" + str(phase).zfill(3))
        lines.extend(["", "#print axioms " + name, "end " + NAMESPACE])
        save(MODULE_ROOT + ".Edges" + str(group).zfill(2), "\n".join(lines))

    final = ["import " + MODULE_ROOT + ".Edges" + str(group).zfill(2)
             for group in range(19)]
    final.extend(["", "namespace " + NAMESPACE, *OPTIONS, "",
                  "theorem first228 : N228Construction.First228 Q := by",
                  "  intro t ht"])
    for group in range(18):
        bound = 12*(group+1)
        final.extend([
            "  by_cases h" + str(group) + " : t < " + str(bound),
            "  \u00b7 exact checked_block_" + str(group).zfill(2)
            + " t (by omega) h" + str(group),
        ])
    final.extend([
        "  exact checked_block_18 t (by omega) ht",
        "",
        "theorem ordinary_positive_lychrel :",
        "    0 < N76CycleLift.seed Q 2 2 \u2227",
        "      Agent120.Neutral.Lychrel 10 (N76CycleLift.seed Q 2 2) :=",
        "  N228Construction.lychrel_from_first228 Q first228 2 2 (by decide) (by decide)",
        "",
        "private theorem seed_value_checked : N76CycleLift.seed Q 2 2 = seedValue := by",
        "  decide",
        "",
        "theorem decimal_positive_lychrel :",
        "    0 < seedValue \u2227 Agent120.Neutral.Lychrel 10 seedValue := by",
        "  simpa only [seed_value_checked] using ordinary_positive_lychrel",
        "",
        "#print axioms first228",
        "#print axioms ordinary_positive_lychrel",
        "#print axioms decimal_positive_lychrel",
        '#check "D64B_FIRST228_W19_PHASE41_PREFIX141111_RELAXED_CERTIFICATE_COMPLETE"',
        "end " + NAMESPACE,
    ])
    save(MODULE_ROOT + ".Certificate", "\n".join(final))
    manifest = {
        "schema": "d64b-first228-concrete-certificate-source-manifest-v1",
        "status": "GENERATED_LEAN_SOURCE_UNCOMPILED",
        "case_id": CASE_ID,
        "candidate": pins(candidate_bytes), "python_report": pins(checked_report_bytes),
        "files": outputs, "new_modules": 21, "original_edge_obligations": 228,
        "edge_groups": 19, "edges_per_group": 12,
        "ordinary_seed_a": 2, "ordinary_seed_k": 2,
        "lean_toolchain": "leanprover/lean4:v4.19.0",
        "compiler_invocations_by_generator": 0,
        "native_decide_used": False, "added_axioms": False,
        "reachability_from_196_claimed": False,
    }
    with (root / "certificate_sources.json").open("xb") as handle:
        handle.write((json.dumps(manifest, indent=2) + "\n").encode("utf-8"))
    return manifest

if __name__ == "__main__":
    raise SystemExit("INERT: this generator requires an actual new candidate and its exact checked report.")
