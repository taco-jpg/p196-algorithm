"""Append-only W23 mod11 supplement; no solver and no base-CNF mutation.

Arithmetic formulas are the unchanged charge456_mod11_* dispatch formulas
from the pinned compact_encoding.py. This is an untrusted candidate producer.
The mathematical necessity is the existing Lean caps_phase_charge_table.
"""
from pathlib import Path
import argparse, hashlib, json, re, sys

HERE = Path(__file__).resolve().parent
REUSED = HERE / "reused"
REUSE_PINS = {
    "pinned_bits.py": "906c25eace39f7d476c3ba1e2f8ec379ea09d1c96b15a5601b68bb1f4699a636",
    "compact_encoding.py": "76adf690f5dc64458b9c5f4e8bbab66213d7fc505df0c1e18e1246345f1c37c7",
    "finite_encoding.py": "3ea2a4d650d30743bbf8e14d24b003cd364f4f2d19baf869e712ff1fb55405b8",
}
INPUT_PINS = {
    "cdcl-model.json": "f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58",
    "sat-mapping.json": "68c2c1278088348384fbc7d7b73866cedd1c7e41d0540dbb69a0ab3c6860884b",
    "remaining.cnf": "0c0bd25b053d6a1c235525b49f2e7aaf4c1a1f2df73e5fafbc9307c9304b05ad",
}
PHASE_PIN = "58187e5650b4687f3abf5f226a1aba948fdd899719309b05c002a8bd951b187d"
ORIENTATION_PIN = "ada961df1c000ba587a1c9c003a3ed4f27d0197a25f428c4f9e599b94a830243"
BASE_NV, BASE_CLAUSES = 306606, 1181020

def sha256(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for block in iter(lambda: f.read(1024*1024), b""):
            h.update(block)
    return h.hexdigest()

for name, expected in REUSE_PINS.items():
    assert sha256(REUSED/name) == expected, ("reused source", name)
sys.path.insert(0, str(REUSED))
from compact_encoding import StreamBits

def projection11(b, row):
    # Exact charge456_mod11_projection formula.
    return b.subtract_if_ge(row, 11)

def plus11(b, left, right):
    # Exact charge456_mod11_plus formula; inputs each lie in [0,10].
    total = b.add(left, right, 5)[0]
    return b.subtract_if_ge(total, 11)

def minus11(b, left, right):
    # Exact charge456_mod11_minus formula, including the original +12.
    right = list(right)+[-1]*(5-len(right))
    diff = b.add(left, [-x for x in right], 5)[0]
    shifted = b.add(diff, b.const(12, 5), 5)[0]
    return b.subtract_if_ge(shifted, 11)

def row_charge11(b, rows):
    assert len(rows) > 0
    result = projection11(b, rows[0])
    for j, row in enumerate(rows[1:], start=1):
        residue = projection11(b, row)
        result = minus11(b, result, residue) if j % 2 else plus11(b, result, residue)
    return result

def odd_width_charges():
    path = HERE/"PhaseCharge.lean.txt"
    assert sha256(path) == PHASE_PIN
    assert sha256(HERE/"AlternatingCharge.lean.txt") == ORIENTATION_PIN
    source = path.read_text()
    matches = re.findall(r"^def oddWidthCharges : List Nat := (\[[0-9,]+\])$", source, re.M)
    assert len(matches) == 1
    charges = json.loads(matches[0])
    assert len(charges) == 240 and all(type(x) is int and 0 <= x < 11 for x in charges)
    assert charges[0] == 6
    # Exact existing Lean definition fixes the source-list orientation.
    orientation = (HERE/"AlternatingCharge.lean.txt").read_text()
    assert "def alternatingSum : List Nat → Int\n  | [] => 0\n  | a :: as => (a : Int) - alternatingSum as" in orientation
    return charges

def load_original(input_dir):
    root = Path(input_dir).resolve()
    for name, expected in INPUT_PINS.items():
        assert sha256(root/name) == expected, ("original input", name)
    model = json.loads((root/"cdcl-model.json").read_text())
    mapping = json.loads((root/"sat-mapping.json").read_text())
    with (root/"remaining.cnf").open() as f:
        assert f.readline().split() == ["p", "cnf", str(BASE_NV), str(BASE_CLAUSES)]
    assert len(model["dom"]) == len(model["names"]) == len(mapping["bits"]) == 28096
    assert len(model["X"]) == 240 and all(len(row) == 23 for row in model["X"])
    assert len({v for row in model["X"] for v in row}) == 240*23
    assert len(model["cons"]) == 17040
    for t, row in enumerate(model["X"]):
        for j, v in enumerate(row):
            assert model["names"][v] == f"x_{t}_{j}"
            mask = model["dom"][v]
            assert type(mask) is int and 0 < mask < (1 << 19)
            bits = mapping["bits"][v]
            assert 1 <= len(bits) <= 5
            assert all(type(x) is int and 1 <= abs(x) <= BASE_NV for x in bits)
            assert mask < (1 << (1 << len(bits)))
    assert mapping["model_metadata"] == model["metadata"]
    return root, model, mapping

def emit_supplement(input_dir, output_dir):
    original, model, mapping = load_original(input_dir)
    charges = odd_width_charges()
    outdir = Path(output_dir).resolve()
    assert outdir != original and original not in outdir.parents, "separate owned output directory required"
    outdir.mkdir(parents=True, exist_ok=True)
    target = outdir/"phasecharge-extra.cnf"
    progress = []
    with target.open("x+") as out:
        out.write(" "*127+"\n")
        def emit(clause):
            assert all(1 <= abs(x) for x in clause)
            out.write(" ".join(map(str, clause))+" 0\n")
        b = StreamBits(emit)
        b.nv = BASE_NV
        for t in range(240):
            start_nv, start_count = b.nv, b.count
            ids = model["X"][t]
            result = row_charge11(b, [mapping["bits"][v] for v in ids])
            b.eqbits(result, b.const(charges[t], 5))
            progress.append({
                "phase": t, "target": charges[t], "semantic_X_ids": ids,
                "new_variables": b.nv-start_nv, "clauses": b.count-start_count,
                "output_literals": result,
            })
            b.cache.clear()
        header = f"p cnf {b.nv} {b.count}"
        assert len(header) < 127
        out.seek(0); out.write(header+" "*(127-len(header))+"\n")
    # This preparation never opens a base input for writing.
    for name, expected in INPUT_PINS.items():
        assert sha256(original/name) == expected, ("original changed during preparation", name)
    table_path = outdir/"odd-width-charges.json"
    with table_path.open("x") as out:
        out.write(json.dumps(charges)+"\n")
    metadata = {
        "status": "CANDIDATE_GENERATOR_SUPPLEMENT_PREPARED_NOT_ACTIVATED",
        "new_lean_theorem": False,
        "solver_invoked": False,
        "original_inputs_unchanged": True,
        "original_inputs_sha256": INPUT_PINS,
        "original_input_archive": {
            "commit": "78cd3c9cd9c5133d743ef1934547c9212242af65",
            "path": "research/checkpoints/4363-w20-t240/receipts/cdcl-input52425.zip",
            "sha256": "f4d92dd9ed906bb01b78034dbcce610d0cbd3cb67893d6aba0cc5db97c499777",
        },
        "source_sha256": sha256(__file__),
        "reused_source_commit": "047f3be3f05ba1b7ac1a3da9c4b441bdad446b2b",
        "reused_sources_sha256": REUSE_PINS,
        "lean_basis": {
            "commit": "1102350db5ca16b0b680ef6a19a97270f796dd0c",
            "module": "P196.W20ScalarT240.PhaseCharge",
            "theorem": "W20ScalarT240.caps_phase_charge_table",
            "source_sha256": PHASE_PIN,
            "width": 23, "phase_count": 240,
            "formula": "alternatingSum(row t)%11 = oddWidthCharges[t]",
            "orientation": "x0-x1+x2-...-x21+x22",
            "table_sha256": sha256(table_path),
            "full_literal_table_consumed": True,
            "row_periodicity_assumed": False,
        },
        "base_variables": BASE_NV,
        "base_clauses": BASE_CLAUSES,
        "new_variables": b.nv-BASE_NV,
        "auxiliary_interval": [BASE_NV+1, b.nv],
        "supplement_maximum_variable": b.nv,
        "supplement_clauses": b.count,
        "combined_clause_count_if_later_authorized": BASE_CLAUSES+b.count,
        "supplement_sha256": sha256(target),
        "supplement_bytes": target.stat().st_size,
        "separate_file_not_a_standalone_physical_query": True,
        "rows": progress,
        "limits": [
            "Existing Lean theorem supplies necessity; this encoder is not formally verified.",
            "No base clauses or semantic variable IDs are replaced or removed.",
            "No solver, injection, query restart, SAT witness or UNSAT verdict is supplied.",
            "The supplementary circuit is not a checked refutation.",
        ],
    }
    with (outdir/"preparation.json").open("x") as out:
        out.write(json.dumps(metadata, indent=2)+"\n")
    print(json.dumps({k:v for k,v in metadata.items() if k != "rows"}), flush=True)
    return metadata

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--input-dir", required=True)
    ap.add_argument("--output-dir", required=True)
    args = ap.parse_args()
    emit_supplement(args.input_dir, args.output_dir)
