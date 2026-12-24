"""One authorized bounded classification of original pair-equation preimages.

No physical rows, fourth-coordinate edges, SCCs, or prior graph are regenerated.
The 121 source pairs come from the existing saved fourth graph and are checked
against the literal accepted keep1 tables. Each is examined for four binary
(r,s) combinations, retaining the exact original head guard and target keep1.
"""
from pathlib import Path
import hashlib
import json
import re
import traceback

ROOT = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def main():
    intent = json.loads((ROOT / "INTENT.json").read_text())
    with (ROOT / "RUN_STARTED.json").open("x") as handle:
        json.dump({"status": "STARTED_ONCE", "intent_sha256": sha(ROOT / "INTENT.json")}, handle)
        handle.write("\n")
    try:
        for item in intent["source_pins"]:
            assert sha(Path(item["path"])) == item["sha256"], item["path"]
        assert sha(Path(__file__)) == intent["script_sha256"]
        paths = {item["role"]: Path(item["path"]) for item in intent["source_pins"]}
        saved = json.loads(paths["saved_fourth_graph"].read_text())
        certificate = paths["third_certificate"].read_text()

        def table(name):
            body = certificate.split("def " + name + " ", 1)[1].split("\ndef ", 1)[0]
            matches = re.findall(r"\| (\d+) => \[([\d, ]+)\]\.contains x", body)
            result = {int(a): {int(x.strip()) for x in xs.split(",")} for a, xs in matches}
            assert len(result) == 12, name
            return result

        out, inc, after = map(table, ["hasOut", "hasIn", "hasOutAfter"])

        def keep(a, x):
            return x in out.get(a, set()) and x in inc.get(a, set()) and x in after.get(a, set())

        pairs = sorted({tuple(vertex[:2]) for vertex in saved["vertices"]})
        literal_pairs = sorted((a, x) for a in out for x in out[a] & inc[a] & after[a])
        assert len(saved["vertices"]) == 2299
        assert len(saved["edges"]) == 4520
        assert len(pairs) == 121 and pairs == literal_pairs
        exceptional = {(4, 9), (10, 8)}
        saved_incoming = [edge for edge in saved["edges"] if tuple(edge[1][:2]) in exceptional]
        saved_external_incoming = [edge for edge in saved_incoming if tuple(edge[0][:2]) not in exceptional]
        records = []
        for a, x in pairs:
            for r in range(2):
                for s in range(2):
                    # TransparentThirdLocal.pairB / pairY / pairD / pairZ, verbatim arithmetic.
                    b = a % 10 + (a + (x + r) // 10) // 10
                    y = (x + a // 10) % 10 + (a + (x + r) // 10) % 10
                    d = (b + 1) % 10 + (b + (y + s) // 10) % 10
                    z = (y + (b + 1) // 10) % 10 + (y + s) % 10
                    guard_value = b + (y + s) // 10
                    guard = guard_value <= 9
                    target_keep = keep(d, z)
                    admissible = keep(a, x) and target_keep and guard
                    source_exceptional = (a, x) in exceptional
                    target_exceptional = (d, z) in exceptional
                    records.append({"case": len(records), "a": a, "x": x, "r": r, "s": s,
                                    "b": b, "y": y, "d": d, "z": z,
                                    "source_keep1": keep(a, x), "target_keep1": target_keep,
                                    "guard_value": guard_value, "guard": guard,
                                    "admissible": admissible,
                                    "source_exceptional": source_exceptional,
                                    "target_exceptional": target_exceptional,
                                    "counterexample": admissible and target_exceptional and not source_exceptional})
        assert len(records) == 484
        counterexamples = [record for record in records if record["counterexample"]]
        incoming = [record for record in records if record["admissible"] and record["target_exceptional"]]
        payload = {"status": "COMPLETED_SINGLE_CLASSIFICATION",
                   "intent_sha256": sha(ROOT / "INTENT.json"),
                   "records": records,
                   "counterexamples": counterexamples,
                   "exceptional_incoming": incoming,
                   "saved_fourth_exceptional_incoming": saved_incoming,
                   "saved_fourth_external_incoming": saved_external_incoming}
        write_json(ROOT / "CLASSIFICATION.json", payload)
        summary = {"status": "COMPLETED_SINGLE_CLASSIFICATION", "source_pairs": len(pairs),
                   "binary_carry_cases": len(records),
                   "admissible_cases": sum(record["admissible"] for record in records),
                   "counterexample_count": len(counterexamples),
                   "counterexamples": counterexamples,
                   "exceptional_incoming_count": len(incoming), "exceptional_incoming": incoming,
                   "saved_fourth_exceptional_incoming_count": len(saved_incoming),
                   "saved_fourth_external_incoming_count": len(saved_external_incoming),
                   "classification_sha256": sha(ROOT / "CLASSIFICATION.json"),
                   "conclusion_status": "COMPUTATIONAL_ONLY_NOT_A_LEAN_PROOF",
                   "new_physical_query": False, "graph_regenerated": False,
                   "SCC_recomputed": False, "Lean_executed": False}
        write_json(ROOT / "SUMMARY.json", summary)
        print(json.dumps(summary, indent=2))
    except BaseException as error:
        write_json(ROOT / "FAILED.json", {"status": "FAILED_NO_AUTOMATIC_RETRY",
                                          "error": str(error), "traceback": traceback.format_exc()})
        raise


if __name__ == "__main__":
    main()
