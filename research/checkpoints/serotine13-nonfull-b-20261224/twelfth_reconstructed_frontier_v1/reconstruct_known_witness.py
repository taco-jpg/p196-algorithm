"""One bounded deterministic reconstruction of the lost twelve-clock continuation.

Input: exact archived 5000-state checkpoint, with previously finished transitions reused.
Scope: ordinary target [11,11] ++ 0^m, odd source centre, and known witness stop 9700.
This is reconstructed numerical data, not a retained original execution or Lean acceptance.
"""
from pathlib import Path
from datetime import datetime, timezone
from collections import deque
import gzip
import hashlib
import importlib.util
import json
import time

ROOT = Path(__file__).resolve().parent
INPUT_ROOT = ROOT / "original_5000"
OLD = INPUT_ROOT / "twelve_odd_center_diagnostic"
OUT = ROOT / "reconstructed_graph"
MAX_STATES = 50000
MAX_SECONDS = 30
KNOWN_STOP = 9700
EXPECTED_OLD_ARCHIVE = "3d9ac8636e49bf231a38c2b66759c0501a87c6c31447d8e27bd4f0cdcac8f680"
EXPECTED_OLD_HELPER = "f2c714cb32c42457e7db73a6dc2bc60bd87a9a017c7223a459e0d90e808c2053"
EXPECTED_OLD_PHYSICAL = "c9050442009f8a1512d393f3615263957d4c5a7b659a27de824e51d9e7dfea1a"
EXPECTED_VALUES = [
    "2000092000001350099996889",
    "11887091900532350102896891",
    "31756912005855851021975702",
    "52514824021711701043941415",
    "103929758032423413086782940",
    "153217438346747643944712241",
    "295434887693495287779424592",
    "590859865476089684567859184",
    "1072818630963070359136817279",
    "10800004950493774049504999980",
    "19799945544541513455445000781",
    "38499999999973028000000000572",
    "66000000000055066000000000055",
    "121000000000121121000000000121",
]
EXPECTED_WIDTHS = [25,26,26,26,27,27,27,27,28,29,29,29,29,30]
EXPECTED_CARRIES = [1,0,0,1,0,0,0,1,1,0,0,0,1]
EXPECTED_MOD11 = [1,2,0,0,0,0,0,0,0,0,0,0,0,0]
EXPECTED_MOD9 = [8,7,5,1,2,4,8,7,5,1,2,4,8,7]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(name):
    return json.loads((OLD / (name + ".json")).read_text())


def edge_map(e, mapping):
    return {"from": mapping[e["from"]], "to": mapping[e["to"]],
            "input": e["input"], "output": e["output"]}


def pack_json(name, value):
    data = (json.dumps(value, separators=(",", ":")) + "\n").encode()
    (OUT / (name + ".json.gz")).write_bytes(gzip.compress(data, mtime=0))


def source_path(node, parents):
    path = []
    while node:
        e = parents[node]
        assert e is not None
        path.append(e)
        node = e["from"]
    return list(reversed(path))


def ordinary_control(node, centre, tail, final_centre, parents, depths):
    path = source_path(node, parents)
    half = [e["input"] for e in path]
    coefficient_word = half + [centre] + list(reversed(half))
    digits = [min(a, 9) for a in half] + [centre // 2] + [
        a - min(a, 9) for a in reversed(half)]
    seed = sum(d * 10 ** i for i, d in enumerate(digits))
    orbit = [seed]
    for _ in range(13):
        orbit.append(orbit[-1] + int(str(orbit[-1])[::-1]))
    widths = [len(str(n)) for n in orbit]
    carries = [widths[i + 1] - widths[i] for i in range(13)]
    columns = [[int(a) + int(b) for a, b in zip(str(n)[::-1], str(n))]
               for n in orbit]
    m = len(half) - 2
    final_half = [11, 11] + [0] * m + [11, 11]
    final_word = final_half + [0] + list(reversed(final_half))
    palindromes = [i for i, n in enumerate(orbit) if str(n) == str(n)[::-1]]
    valid = (m >= 4 and widths[0] == 2 * m + 5
             and columns[0] == coefficient_word
             and carries[:12] == [1,0,0,1,0,0,0,1,1,0,0,0]
             and widths[12] == 2 * m + 9 and columns[12] == final_word
             and palindromes == [13] and carries[12] == 1)
    return {
        "verification": "RECONSTRUCTED_NUMERICAL_CONTROL_PENDING_LEAN",
        "node": node, "source_pairs": depths[node], "source_center": centre,
        "final_extra_pairs": list(tail), "final_center": final_centre,
        "path": path, "source_half": half, "source_coefficients": coefficient_word,
        "source_digits_little_endian": digits, "seed": str(seed),
        "orbit": [str(n) for n in orbit], "widths": widths, "carries": carries,
        "coefficient_rows": columns, "residues_mod11": [n % 11 for n in orbit],
        "residues_mod9": [n % 9 for n in orbit],
        "palindrome_indices": palindromes, "m": m,
        "canonical_arithmetic_valid": valid,
        "actual196_membership_claimed": False,
        "missing_actual_conditions": ["source modulo11 is1", "m10 is below pending minimum12"],
    }


def main():
    assert not (OUT / "reconstruction_started.json").exists(), "No second automatic run"
    OUT.mkdir(parents=True, exist_ok=True)
    started_at = datetime.now(timezone.utc).isoformat()
    (OUT / "reconstruction_started.json").write_text(json.dumps({
        "status": "STARTED_ONE_AUTHORIZED_RECONSTRUCTION",
        "started_at_utc": started_at, "script_sha256": digest(Path(__file__)),
        "stop_node": KNOWN_STOP, "max_states": MAX_STATES,
        "max_seconds": MAX_SECONDS,
    }, indent=2) + "\n")
    assert digest(ROOT / "original_5000_snapshot.tar.gz") == EXPECTED_OLD_ARCHIVE
    assert digest(INPUT_ROOT / "explore_twelfth_odd_center.py") == EXPECTED_OLD_HELPER
    assert digest(INPUT_ROOT / "explore_twelfth_prefix_four.py") == EXPECTED_OLD_PHYSICAL
    manifest = json.loads((ROOT / "original_5000_snapshot.manifest.json").read_text())
    for row in manifest["files"]:
        p = INPUT_ROOT / row["path"]
        assert p.stat().st_size == row["bytes"] and digest(p) == row["sha256"], row["path"]
    spec = importlib.util.spec_from_file_location(
        "preserved_twelfth_odd", INPUT_ROOT / "explore_twelfth_odd_center.py")
    old = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(old)
    physical = old.physical
    assert physical.CLOCK == (1,0,0,1,0,0,0,1,1,0,0,0)
    original_nodes = [old.node_tuple(n) for n in read("nodes")]
    original_edges = read("edges")
    original_parents, original_depths = read("parents"), read("depths")
    original_completed, original_frontier = read("completed"), read("frontier")
    original_report = read("report")
    keep = [i for i, n in enumerate(original_nodes) if n[1] <= 6]
    mapping = {old_id: new_id for new_id, old_id in enumerate(keep)}
    nodes = [original_nodes[i] for i in keep]
    depths = [original_depths[i] for i in keep]
    parents = [None if original_parents[i] is None
               else edge_map(original_parents[i], mapping) for i in keep]
    edges = [edge_map(e, mapping) for e in original_edges
             if e["from"] in mapping and e["to"] in mapping]
    completed = {mapping[i] for i in original_completed if i in mapping}
    old_interrupted = original_report["interrupted_expansion"]
    interrupted_old_id = old_interrupted["node"]
    resume_id = mapping[interrupted_old_id]
    queue = deque([resume_id] + [mapping[i] for i in original_frontier if i in mapping])
    index = {n: i for i, n in enumerate(nodes)}
    old_count = len(nodes)
    assert (len(nodes), len(edges), len(completed), len(queue)) == (3880, 5679, 2595, 1285)
    resumed_children = old_interrupted["next_child_index"]
    checked_centres = 0
    expanded = 0
    witness = None
    interrupted = None
    rejected = []
    status = "RUNNING"
    last_popped = None
    started = time.monotonic()
    deadline = started + MAX_SECONDS
    while queue:
        if time.monotonic() >= deadline:
            status = "WALL_BOUND_REACHED"
            break
        if queue[0] > KNOWN_STOP:
            status = "KNOWN_WITNESS_STOP_NOT_REPRODUCED"
            break
        source_id = queue.popleft()
        last_popped = source_id
        ports, grammar = nodes[source_id]
        if source_id >= old_count and grammar == 6:
            for digit in range(10):
                if time.monotonic() >= deadline:
                    status = "WALL_BOUND_REACHED"
                    break
                checked_centres += 1
                for tail, centre in old.flush(ports, (), 2 * digit):
                    if tail == (11, 11) and centre == 0:
                        candidate = ordinary_control(source_id, 2 * digit, tail, centre,
                                                     parents, depths)
                        if candidate["canonical_arithmetic_valid"]:
                            witness = candidate
                            status = "KNOWN_FULL_CANONICAL_CONTROL_RECONSTRUCTED"
                            break
                        rejected.append(candidate)
                if witness:
                    break
            if witness or status == "WALL_BOUND_REACHED":
                break
        if source_id == KNOWN_STOP:
            status = "KNOWN_WITNESS_STOP_NOT_REPRODUCED"
            break
        children = physical.next12(nodes[source_id])
        start_child = resumed_children if source_id == resume_id else 0
        for child_index in range(start_child, len(children)):
            target, a, y = children[child_index]
            if target[1] > 6:
                continue
            if target not in index:
                if len(nodes) >= MAX_STATES:
                    interrupted = {"node": source_id, "next_child_index": child_index,
                                   "remaining_children": len(children) - child_index}
                    status = "STATE_BOUND_REACHED"
                    break
                target_id = len(nodes)
                index[target] = target_id
                nodes.append(target)
                depths.append(depths[source_id] + 1)
                parents.append({"from": source_id, "to": target_id, "input": a, "output": y})
                queue.append(target_id)
            edges.append({"from": source_id, "to": index[target], "input": a, "output": y})
        if interrupted:
            break
        completed.add(source_id)
        expanded += 1
    else:
        status = "QUEUE_EXHAUSTED"
    search_seconds = time.monotonic() - started
    report = {
        "status": status, "provenance": "RECONSTRUCTED_FROM_RETAINED_ORIGINAL_5000_ARCHIVE",
        "verification": "NUMERICAL_ONLY_PENDING_LEAN",
        "started_at_utc": started_at,
        "finished_at_utc": datetime.now(timezone.utc).isoformat(),
        "limits": {"states": MAX_STATES, "wall_seconds": MAX_SECONDS,
                   "do_not_expand_at_or_beyond_known_witness": KNOWN_STOP},
        "seconds": search_seconds, "states": len(nodes), "edges": len(edges),
        "completed_nodes": len(completed), "frontier_nodes": len(queue),
        "newly_expanded_nodes": expanded, "checked_source_centres": checked_centres,
        "rejected_noncanonical_controls": len(rejected),
        "maximum_depth": max(depths), "last_popped": last_popped,
        "interrupted_expansion": interrupted,
        "original_input_states": len(original_nodes), "retained_input_states": old_count,
        "retained_input_edges": 5679, "retained_completed_nodes": 2595,
        "old_completed_transitions_repeated": 0,
        "clock": list(physical.CLOCK),
        "ordinary_target": "[11,11] ++ replicate m 0",
        "flush_pair_target": [11, 11], "final_center": 0,
        "source_center": "some (2*d), 0 <= d < 10",
        "original_continuation_script_retained": False,
        "original_continuation_script_observed_sha256":
            "3d85f2a132683ca113e40cd8f3683aab7ddaa478f2c45bd5a00446184ce3c97a",
        "reconstruction_script_sha256": digest(Path(__file__)),
        "new_inverse_or_W3_graph": False, "native_processes": 0,
        "complete_exclusion_claimed": False, "actual196_membership_claimed": False,
    }
    arrays = {"nodes": nodes, "edges": edges, "depths": depths, "parents": parents,
              "frontier": list(queue), "completed": sorted(completed),
              "old_id_mapping": keep, "interrupted_expansion": interrupted,
              "rejected_controls": rejected}
    for name, value in arrays.items():
        pack_json(name, value)
    (OUT / "witness.json").write_text(json.dumps(witness, indent=2) + "\n")
    (OUT / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    if witness:
        (OUT / "witness_resume.json").write_text(json.dumps({
            "node": witness["node"], "node_popped": True, "node_expanded": False,
            "first_unchecked_center_digit": witness["source_center"] // 2 + 1,
            "all_source_transitions_unexpanded": True,
            "resume_queue_front": witness["node"],
            "remaining_queue_count": len(queue),
        }, indent=2) + "\n")
    checks = {
        "status": status,
        "preloss_counts_match":
            (len(nodes),len(edges),len(completed),len(queue),expanded,checked_centres,max(depths))
            == (16055,25526,9700,6354,7105,58202,13),
        "known_witness_found": bool(witness and witness["node"] == KNOWN_STOP),
        "fourteen_values_match": bool(witness and witness["orbit"] == EXPECTED_VALUES),
        "fourteen_widths_match": bool(witness and witness["widths"] == EXPECTED_WIDTHS),
        "thirteen_carries_match": bool(witness and witness["carries"] == EXPECTED_CARRIES),
        "fourteen_mod11_match": bool(witness and witness["residues_mod11"] == EXPECTED_MOD11),
        "fourteen_mod9_match": bool(witness and witness["residues_mod9"] == EXPECTED_MOD9),
        "nothing_expanded_beyond_known_witness": last_popped is None or last_popped <= KNOWN_STOP,
        "native_processes": 0,
    }
    (OUT / "reconstruction_checks.json").write_text(json.dumps(checks, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    print(json.dumps(checks, indent=2))
    assert all(v for k, v in checks.items() if isinstance(v, bool)), checks


if __name__ == "__main__":
    main()
