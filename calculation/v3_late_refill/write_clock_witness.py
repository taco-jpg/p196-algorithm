#!/usr/bin/env python3
"""Emit a finite Lean witness without repeating the bounded graph search."""
import argparse
import hashlib
import json
from pathlib import Path


def lean_list(xs):
    if not xs or not isinstance(xs[0], list):
        return "[" + ",".join(map(str, xs)) + "]"
    return "[\n  " + ",\n  ".join(lean_list(x) for x in xs) + "]"


def extract_witness(r):
    nodes, edges = r["nodes"], r["edges"]
    cycle = r["abstractCycle"]
    cs, controls = cycle["states"], cycle["ports"]
    for i, h, j in zip(cs, controls, cs[1:]):
        edge = next(e for e in edges if e["source"] == i and e["inlet"] == h
                    and e.get("target") == j)
        assert edge["output"] == nodes[j]["prefix"]
    start, path = cs[0], []
    while nodes[start]["predecessor"] is not None:
        previous, h = nodes[start]["predecessor"]
        path.append(dict(**{"from": previous}, port=h, to=start))
        start = previous
    path.reverse()
    return dict(status="COMPUTATIONAL_EVIDENCE_ONLY", sourcePin=r["sourcePin"],
        cycleStates=[nodes[i]["state"] for i in cs],
        cyclePrefixes=[nodes[i]["prefix"] for i in cs[:-1]], cyclePorts=controls,
        cycleExactFullPrefixEquality=True, entryRootIndex=start,
        entryRoot=nodes[start]["state"], entryPath=path,
        entryPrefixes=[nodes[path[0]["from"]]["prefix"]] +
            [nodes[e["to"]]["prefix"] for e in path],
        entryPorts=[e["port"] for e in path],
        entryOffsets=[8+nodes[e["from"]]["depthFromLevelEight"] for e in path])


def main():
    ap = argparse.ArgumentParser()
    source = ap.add_mutually_exclusive_group(required=True)
    source.add_argument("--witness", type=Path)
    source.add_argument("--diagnostic", type=Path)
    ap.add_argument("--witness-out", type=Path)
    ap.add_argument("--levels", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    if args.diagnostic:
        raw = (json.dumps(extract_witness(json.loads(args.diagnostic.read_text())),
                          sort_keys=True, indent=2) + "\n").encode()
        if args.witness_out:
            args.witness_out.write_bytes(raw)
    else:
        raw = args.witness.read_bytes()
    w = json.loads(raw)
    levels = json.loads(args.levels.read_text())["levels"]
    seed = next(p for p in levels[8] if p[:len(w["entryPrefixes"][0])] == w["entryPrefixes"][0])
    assert len(w["entryPorts"]) == 22 and len(w["entryPrefixes"]) == 23
    assert len(w["cyclePorts"]) == len(w["cyclePrefixes"]) == 24
    assert w["entryPrefixes"][-1] == w["cyclePrefixes"][0]
    text = '''import P196.V3ProtectedFront.AfterContact

/-! A finite obstruction to the source-directed first-defect abstraction.
The entry is a prefix of a retained level-eight word. Twenty-two selected
inlet steps lead to an exact twenty-four-step cycle of width37 prefixes.
The inlet bits here are prescribed witnesses, not asserted actual carries
of any single full centre. This is not an ordinary orbit or pump theorem.
Witness JSON SHA256: ''' + hashlib.sha256(raw).hexdigest() + '''
-/
namespace V3ProtectedFront.PostContactClockAbstract
open P8SharpShield V3ProtectedFront.AfterContact
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

'''
    for name, data in (("retainedSeed", seed), ("entryRows", w["entryPrefixes"]),
                       ("entryPorts", w["entryPorts"]), ("cycleRows", w["cyclePrefixes"]),
                       ("cyclePorts", w["cyclePorts"])):
        typ = "List (List Nat)" if data and isinstance(data[0], list) else "List Nat"
        text += "def " + name + " : " + typ + " := " + lean_list(data) + "\n\n"
    text += '''theorem entry_from_retained : retainedSeed∈levels 8 ∧
    (entryRows.getD 0 []).IsPrefix retainedSeed := by decide +kernel

theorem entry_checked : ∀ i : Fin 22,
    let P := entryRows.getD i.val []
    let h := entryPorts.getD i.val 0
    Ready P ∧ h≤1 ∧ gamma P h=1-i.val%2 ∧
      (entryRows.getD (i.val+1) []).IsPrefix (branchPrefix P h) := by
  decide +kernel

theorem entry_endpoint : entryRows.getD 22 []=cycleRows.getD 0 [] := by
  decide +kernel

theorem cycle_checked : ∀ i : Fin 24,
    let P := cycleRows.getD i.val []
    let h := cyclePorts.getD i.val 0
    P.length=37 ∧ Ready P ∧ h≤1 ∧ gamma P h=1-i.val%2 ∧
      branchPrefix P h=cycleRows.getD ((i.val+1)%24) [] := by
  decide +kernel

#print axioms entry_from_retained
#print axioms entry_checked
#print axioms entry_endpoint
#print axioms cycle_checked
end V3ProtectedFront.PostContactClockAbstract
'''
    args.out.write_text(text)
    print(json.dumps({"path": str(args.out), "bytes": len(text.encode()),
                      "sha256": hashlib.sha256(text.encode()).hexdigest()}))


if __name__ == "__main__":
    main()
