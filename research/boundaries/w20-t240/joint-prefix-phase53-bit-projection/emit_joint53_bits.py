"""INACTIVE nine-clause bit projection of original actual Joint53 support.

Read exact retained inputs. Reuse only pinned pure literal helpers.
No solver, propagation, physical-prefix census, or original-input write.
"""
from pathlib import Path
import argparse, ast, hashlib, itertools, json, os, zipfile

PINS = {
    "archive": "f4d92dd9ed906bb01b78034dbcce610d0cbd3cb67893d6aba0cc5db97c499777",
    "cdcl-model.json": "f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58",
    "sat-mapping.json": "68c2c1278088348384fbc7d7b73866cedd1c7e41d0540dbb69a0ab3c6860884b",
    "encoding-receipt.json": "6308da104a076301478d199dcf3d0e9918e9a63f4f15e0b1e88b9fdb576068ca",
    "cdcl_encoding.py": "7c44158a4f3a10f1102f7820fee5d142f0cbc380acb78f76efa231cc81132488",
    "helper": "7eb795c4e7c097b9ce69fb40404237abf1faead4e36b29164550aa0b74279cda",
}
LEAN_SHA = "9dea2ea8bd62cecaebfdb1e65311a2a02b41a6aa961d8ce2abd9b9c45a5c7423"
PREFIX = "research/checkpoints/4363-w20-t240/"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def assignments_for_values(rows):
    assignment = {}
    for bits, number in rows:
        assert 0 <= number < (1 << len(bits))
        for i, literal in enumerate(bits):
            wanted = bool((number >> i) & 1)
            if abs(literal) == 1:
                assert wanted == (literal > 0)
            else:
                value = wanted if literal > 0 else not wanted
                if abs(literal) in assignment:
                    assert assignment[abs(literal)] == value
                assignment[abs(literal)] = value
    return assignment

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--helper", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    outputs = [args.output / n for n in
        ("joint53-bits-extra.cnf", "receipt.json", "mapping-input.json")]
    assert all(not p.exists() for p in outputs), "Refusing to overwrite prior output."
    archive_bytes = args.archive.read_bytes()
    helper_bytes = args.helper.read_bytes()
    assert sha(archive_bytes) == PINS["archive"]
    assert sha(helper_bytes) == PINS["helper"]
    lean_path = Path(__file__).with_name("OuterJoint53Bits.lean.txt")
    assert sha(lean_path.read_bytes()) == LEAN_SHA
    with zipfile.ZipFile(args.archive) as archive:
        inputs = {}
        for name in ("cdcl-model.json", "sat-mapping.json",
                     "encoding-receipt.json", "cdcl_encoding.py"):
            raw = archive.read(PREFIX + name)
            assert sha(raw) == PINS[name], name
            inputs[name] = raw
        with archive.open(PREFIX + "remaining.cnf") as cnf:
            assert cnf.readline().split() == [b"p", b"cnf", b"306606", b"1181020"]
            assert cnf.readline().split() == [b"1", b"0"]
    model = json.loads(inputs["cdcl-model.json"])
    mapping = json.loads(inputs["sat-mapping.json"])
    encoded = json.loads(inputs["encoding-receipt.json"])
    assert encoded["variables"] == 306606 and encoded["clauses"] == 1181020
    assert encoded["cnf_sha256"] == "0c0bd25b053d6a1c235525b49f2e7aaf4c1a1f2df73e5fafbc9307c9304b05ad"
    assert mapping["model_metadata"] == model["metadata"]
    assert model["metadata"]["frontier_nodes"] == 52425
    assert len(model["X"]) == 240 and all(len(row) == 23 for row in model["X"])
    assert len(mapping["bits"]) == len(model["dom"])
    # Execute only these unchanged pure helpers; never import the original builder.
    parsed = ast.parse(helper_bytes.decode())
    defs = [n for n in parsed.body if isinstance(n, ast.FunctionDef)
            and n.name in {"norm", "truth", "value"}]
    assert {n.name for n in defs} == {"norm", "truth", "value"} and len(defs) == 3
    scope = {}
    exec(compile(ast.Module(body=defs, type_ignores=[]), "pinned_literal_helpers", "exec"), scope)
    norm, truth, decode = (scope[n] for n in ("norm", "truth", "value"))
    clauses, bindings, row_controls = [], [], []
    totals = {"literal_assignments": 0, "original_domain_pairs": 0,
              "relation_true": 0, "relation_false": 0}
    for t in (53, 133, 213):
        yi, zi = model["X"][t][1], model["X"][t][2]
        yb, zb = mapping["bits"][yi], mapping["bits"][zi]
        assert len(yb) >= 3 and len(zb) >= 5
        a, b, c = yb[2], zb[3], zb[4]
        raw = [[a, -b], [a, -c], [-a, b, c]]
        normalized = [norm(row) for row in raw]
        assert all(row is not None and row for row in normalized)
        assert len({tuple(row) for row in normalized}) == 3
        clauses.extend(normalized)
        used = sorted({abs(lit) for lit in (a, b, c) if abs(lit) != 1})
        literal_cases = 0
        for values in itertools.product((False, True), repeat=len(used)):
            assignment = dict(zip(used, values))
            expected = truth(a, assignment) == (truth(b, assignment) or truth(c, assignment))
            observed = all(any(truth(lit, assignment) for lit in row) for row in normalized)
            assert expected == observed, (t, assignment)
            literal_cases += 1
        yd = [v for v in range(19) if (model["dom"][yi] >> v) & 1]
        zd = [v for v in range(19) if (model["dom"][zi] >> v) & 1]
        assert yd == [10, 14]
        cases = good = bad = 0
        for y, z in itertools.product(yd, zd):
            assignment = assignments_for_values(((yb, y), (zb, z)))
            assert decode(yb, assignment) == y and decode(zb, assignment) == z
            expected = ((y >> 2) & 1) == (((z >> 3) & 1) | ((z >> 4) & 1))
            observed = all(any(truth(lit, assignment) for lit in row) for row in normalized)
            assert expected == observed, (t, y, z)
            cases += 1
            good += int(expected)
            bad += int(not expected)
        item = {"phase": t, "columns": [1, 2], "finite_ids": [yi, zi],
            "domain_masks": [model["dom"][yi], model["dom"][zi]],
            "domain_values": [yd, zd], "full_bits": [yb, zb],
            "selected_bit_indices": [2, 3, 4],
            "selected_literals": [a, b, c], "raw_clauses": raw,
            "normalized_clauses": normalized}
        bindings.append(item)
        row_controls.append({"phase": t, "literal_assignments": literal_cases,
            "original_domain_pairs": cases, "relation_true": good, "relation_false": bad})
        totals["literal_assignments"] += literal_cases
        totals["original_domain_pairs"] += cases
        totals["relation_true"] += good
        totals["relation_false"] += bad
    assert len({i for entry in bindings for i in entry["finite_ids"]}) == 6
    assert len(clauses) == 9 and len({tuple(row) for row in clauses}) == 9
    assert all(2 <= abs(lit) <= 306606 for row in clauses for lit in row)
    data = ("c INACTIVE Joint53 bit projection; accepted joint support, bit-leaf gate pending\n"
            "p cnf 306606 9\n" +
            "".join(" ".join(map(str, row)) + " 0\n" for row in clauses)).encode()
    mapping_record = {"input_pins": PINS, "bindings": bindings,
        "original_model_metadata": model["metadata"],
        "mapping_convention": "Little-endian natural-value bits; literal1 is fixed true by original CNF."}
    receipt = {"status": "PREPARED_INACTIVE_PENDING_BIT_LEAF_GATE_AND_INDEPENDENT_REVIEW",
        "source_sha256": sha(Path(__file__).read_bytes()), "lean_source_sha256": LEAN_SHA,
        "source_commit": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
        "input_pins": PINS, "original_query_unchanged": True,
        "original_cnf_sha256": encoded["cnf_sha256"], "original_clause_count": 1181020,
        "existing_max_variable": 306606, "new_variables": 0, "clauses": 9,
        "payload_sha256": sha(data), "payload_bytes": len(data),
        "bindings": bindings, "controls": totals, "row_controls": row_controls,
        "formal_basis": {"joint_source": "eae1efdeedf824aa795c7ab8eff11713138589dc",
            "joint_theorem": "W20ScalarT240.OuterJoint53To61.caps_pair_domain",
            "joint_gate": 51581376289,
            "joint_gate_status": "Mathematical compile/replay/audit passed; later reference check failed.",
            "leaf_status": "SOURCE_ONLY_NOT_COMPILED",
            "leaf_theorems": ["W20ScalarT240.OuterJoint53Bits.joint_pair_bit_predicate",
                              "W20ScalarT240.OuterJoint53Bits.caps_bit_predicate"],
            "premises": "Original capsB width rows=true, width>=3, k:Fin3; instantiated at width23.",
            "scope": "Necessary bit projection only; no converse JointPair characterization or cap witness."},
        "solver_calls": 0, "propagation_calls": 0, "lean_compiler_calls": 0,
        "physical_prefix_census_calls": 0, "original_builder_executed": False,
        "input_archive_commit": "78cd3c9cd9c5133d743ef1934547c9212242af65"}
    assert sha(args.archive.read_bytes()) == PINS["archive"]
    assert sha(args.helper.read_bytes()) == PINS["helper"]
    outputs[0].write_bytes(data)
    outputs[1].write_text(json.dumps(receipt, indent=2) + "\n")
    outputs[2].write_text(json.dumps(mapping_record, indent=2) + "\n")
    print(json.dumps({k: receipt[k] for k in
        ("status", "clauses", "new_variables", "payload_sha256", "payload_bytes", "controls")}))
if __name__ == "__main__":
    main()
