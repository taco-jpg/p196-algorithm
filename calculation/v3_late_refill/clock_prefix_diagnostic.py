#!/usr/bin/env python3
"""Source-directed clock diagnostic, starting from accepted level 8 only.

COMPUTATIONAL EVIDENCE ONLY. Independent inward bits overapproximate actual
centres. An abstract cycle is not an ordinary orbit or a pump certificate.
No first-eight-step enumeration or global front-state census is performed.
"""
import argparse
import ast
from collections import deque
import gzip
import hashlib
import json
from pathlib import Path

SOURCE_PIN = "180769d9d2749fa77b8ae7711dadb7da11f83234"
ROOT = Path(__file__).resolve().parents[2]


def table(text, name):
    a = text.index("[", text.index(":=", text.index("def " + name + " ")))
    depth = 0
    for b in range(a, len(text)):
        depth += (text[b] == "[") - (text[b] == "]")
        if depth == 0:
            return ast.literal_eval(text[a:b + 1])
    raise ValueError(name)


def norm(word, carry):
    digits = []
    for x in word:
        digits.append((x + carry) % 10)
        carry = (x + carry) // 10
    return digits, carry


def branch(word, inlet):
    low, _ = norm(word, 0)
    high, gamma = norm(word[::-1], inlet)
    ready = bool(word) and all(0 <= x <= 18 for x in word)
    ready = ready and (gamma != 0 or high[-1] != 0)
    aligned = high if gamma == 0 else high[1:] + [1]
    output = [x + y for x, y in zip(low, aligned[::-1])]
    return output, gamma, ready


def calculate(args):
    data_bytes = args.data.read_bytes()
    levels_bytes = args.levels.read_bytes()
    data_text = data_bytes.decode()
    caps, tiles = [table(data_text, n) for n in ("rootHeads", "outerBands")]
    old = json.loads(levels_bytes)
    accepted = old["levels"][8]
    assert len(accepted) == 38
    assert all(len(p) == 41 and p[:38] == caps[4][:38] for p in accepted)
    assert all(p[38] in (0, 9) for p in accepted)

    def reference(phase, length):
        cap, tile = caps[phase], tiles[phase]
        return (cap + tile * ((max(0, length - len(cap)) + len(tile) - 1) // len(tile)))[:length]

    def prefix(s):
        phase, position, value, neighbor = s
        return reference(phase, position) + [value, neighbor]

    roots = sorted({(4, 38, p[38], p[39]) for p in accepted})
    states = list(roots)
    ids = {s: i for i, s in enumerate(states)}
    depths = [0] * len(states)
    parent = [None] * len(states)
    todo = deque(range(len(states)))
    edges = []
    truncated = []
    while todo:
        index = todo.popleft()
        state = states[index]
        phase, position, value, neighbor = state
        p = prefix(state)
        assert value != reference(phase, position + 1)[position]
        if depths[index] >= args.max_depth:
            truncated.append(dict(source=index, reason="depth_limit"))
            continue
        for inlet in (0, 1):
            if len(edges) >= args.max_edges:
                truncated.append(dict(source=index, inlet=inlet, reason="edge_limit"))
                continue
            output, gamma, ready = branch(p, inlet)
            e = dict(source=index, inlet=inlet, gamma=gamma,
                     expectedGamma=1-phase % 2, output=output, ready=ready)
            edges.append(e)
            if not ready:
                e["status"] = "canonical_guard_unresolved"
                continue
            if gamma != 1-phase % 2:
                e["status"] = "clock_mismatch"
                continue
            next_phase = (phase + 1) % 8
            ref = reference(next_phase, len(output))
            mismatch = next((j for j, (x, y) in enumerate(zip(output, ref)) if x != y), None)
            if mismatch is None:
                e["status"] = "no_retained_defect"
                continue
            if mismatch + 1 >= len(output):
                e["status"] = "unknown_next_neighbor"
                e["firstMismatch"] = mismatch
                continue
            if mismatch > args.max_position:
                e["status"] = "position_limit"
                e["firstMismatch"] = mismatch
                continue
            target = (next_phase, mismatch, output[mismatch], output[mismatch+1])
            assert output[:mismatch+2] == prefix(target)
            if target not in ids:
                if len(states) >= args.max_states:
                    e["status"] = "state_limit"
                    e["targetState"] = target
                    continue
                ids[target] = len(states)
                states.append(target)
                depths.append(depths[index] + 1)
                parent.append((index, inlet))
                todo.append(ids[target])
            e.update(status="retained", target=ids[target], delta=mismatch-position)

    outgoing = [[] for _ in states]
    for e in edges:
        outgoing[e["source"]].append(e)
    # Least universal clock-failure attractor. Unresolved guards and boundary
    # information losses are not counted as clock failures.
    ranks = {}
    changed = True
    while changed:
        changed = False
        for i, es in enumerate(outgoing):
            if i in ranks or len(es) != 2:
                continue
            if all(e["status"] == "clock_mismatch" or
                   (e["status"] == "retained" and e["target"] in ranks) for e in es):
                ranks[i] = 1 + max([ranks[e["target"]] for e in es if e["status"] == "retained"] or [0])
                changed = True
    # Produce one repeated-state witness, if reachable after deleting failure
    # and unresolved edges. This witnesses only an abstract port continuation.
    color = [0] * len(states)
    stack = []
    path_edges = []
    cycle = None
    def visit(i):
        nonlocal cycle
        color[i] = 1
        stack.append(i)
        for e in outgoing[i]:
            if e["status"] != "retained":
                continue
            j = e["target"]
            if color[j] == 0:
                path_edges.append(e)
                if visit(j):
                    return True
                path_edges.pop()
            elif color[j] == 1:
                k = stack.index(j)
                cycle = dict(states=stack[k:] + [j],
                    ports=[x["inlet"] for x in path_edges[k:]] + [e["inlet"]])
                return True
        stack.pop()
        color[i] = 2
        return False
    for i in range(len(states)):
        if color[i] == 0 and visit(i):
            break
    histogram = {}
    for e in edges:
        histogram[e["status"]] = histogram.get(e["status"], 0) + 1
    first_clock_depth = min((depths[e["source"]] for e in edges if e["status"] == "clock_mismatch"), default=None)
    result = dict(status="COMPUTATIONAL_EVIDENCE_ONLY", sourcePin=SOURCE_PIN,
        inputDataSha256=hashlib.sha256(data_bytes).hexdigest(),
        retainedLevelsSha256=hashlib.sha256(levels_bytes).hexdigest(),
        startOffsetAfterContact=8, originalRetainedPrefixCount=38,
        abstraction="Keep the complete reference prefix through its first defect and one following coefficient; retain both inward normalization bits. Exact prefix recuts overapproximate actual bounded centres.",
        limits=dict(states=args.max_states, edges=args.max_edges, depth=args.max_depth, position=args.max_position),
        roots=list(range(len(roots))),
        nodes=[dict(state=s, depthFromLevelEight=depths[i], predecessor=parent[i], prefix=prefix(s)) for i,s in enumerate(states)],
        edges=edges, truncated=truncated, edgeStatusCounts=histogram,
        clockFailureRanks={str(i): r for i,r in sorted(ranks.items())},
        allRootsForceClockFailure=all(i in ranks for i in range(len(roots))),
        firstPossibleClockMismatchOffset=None if first_clock_depth is None else 8+first_clock_depth,
        abstractCycle=cycle,
        limitation="No new Lean theorem or all-time ordinary continuation is established by this diagnostic. Unresolved branches are not physical exclusions; an abstract cycle does not show realizable centre carries.")
    return result


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", type=Path, default=ROOT/"lean/P196/N76AssemblyMod11/Data.lean")
    ap.add_argument("--levels", type=Path, default=Path(__file__).with_name("after_contact_prefix.json"))
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--gzip-out", type=Path)
    ap.add_argument("--max-states", type=int, default=2048)
    ap.add_argument("--max-edges", type=int, default=4096)
    ap.add_argument("--max-depth", type=int, default=256)
    ap.add_argument("--max-position", type=int, default=60)
    args = ap.parse_args()
    result = calculate(args)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(result, sort_keys=True, indent=2) + "\n").encode()
    args.out.write_bytes(raw)
    if args.gzip_out:
        args.gzip_out.parent.mkdir(parents=True, exist_ok=True)
        args.gzip_out.write_bytes(gzip.compress(raw, compresslevel=9, mtime=0))
    print(json.dumps({k: result[k] for k in ("edgeStatusCounts", "allRootsForceClockFailure", "firstPossibleClockMismatchOffset", "abstractCycle")}
        | {"nodes":len(result["nodes"]),"edges":len(result["edges"]),"truncated":len(result["truncated"])}, sort_keys=True))
