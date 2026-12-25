"""Bounded continuation of the saved twelve-clock prefix frontier.

No old inverse or W3 graph is constructed. Initial source centre is some(2*d),
not the old even-width none centre. This is numerical evidence pending Lean.
"""
from pathlib import Path
from datetime import datetime, timezone
from collections import deque
from functools import lru_cache
import hashlib
import importlib.util
import json
import time

ROOT = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("twelfth_prefix", ROOT / "explore_twelfth_prefix_four.py")
physical = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(physical)
physical.nexts = lru_cache(maxsize=200000)(physical.nexts)
physical.feed = lru_cache(maxsize=200000)(physical.feed)
MAX_STATES = 5000
MAX_SECONDS = 30


def terminal(s, c):
    h, lo, hi, delay, started = s
    if not started and not (c is not None and c > 0):
        return False
    if c is None:
        return lo == hi
    return c <= 18 and c % 2 == 0 and (c + lo) // 10 == hi


def terminal_extra(s, c):
    h, lo, hi, delay, started = s
    return () if h == 0 or c is None else ((c + lo) % 10 + max(delay, 0),)


def terminal_center(s, c):
    h, lo, hi, delay, started = s
    if h == 0:
        return None if c is None else 2 * ((c + lo) % 10)
    return 2 * max(delay, 0) if c is None else None


@lru_cache(maxsize=200000)
def finish_layer(s, xs, c):
    if not xs:
        return ((terminal_extra(s, c), terminal_center(s, c)),) if terminal(s, c) else ()
    ans = []
    for y, t in physical.nexts(s, xs[0]):
        for zs, d in finish_layer(t, xs[1:], c):
            ans.append(((y,) + zs, d))
    return tuple(ans)


def flush(ss, xs, c):
    if not ss:
        return ((xs, c),)
    ans = []
    for zs, e in finish_layer(ss[0], xs, c):
        ans.extend(flush(ss[1:], zs, e))
    return tuple(ans)


def grammar_tail(g, ys):
    for y in ys:
        if g == 8:
            return None
        g = physical.next_g(g, y)
        if g is None:
            return None
    return g


def node_tuple(raw):
    return tuple(tuple(p) for p in raw[0]), raw[1]


def main():
    started_utc = datetime.now(timezone.utc).isoformat()
    started = time.monotonic()
    deadline = started + MAX_SECONDS
    saved = ROOT / "twelve_prefix_diagnostic"
    raw_layers = json.loads((saved / "layers.json").read_text())
    raw_edges = json.loads((saved / "edges.json").read_text())
    nodes, index, depths, parents = [], {}, [], []
    for depth, layer in enumerate(raw_layers):
        for raw in layer:
            s = node_tuple(raw)
            if s not in index:
                index[s] = len(nodes)
                nodes.append(s)
                depths.append(depth)
                parents.append(None)
    edges = []
    for e in raw_edges:
        a = index[node_tuple(raw_layers[e["depth"]][e["source_index"]])]
        b = index[node_tuple(raw_layers[e["depth"] + 1][e["target_index"]])]
        row = {"from": a, "to": b, "input": e["input"], "output": e["output"]}
        edges.append(row)
        if b and parents[b] is None:
            parents[b] = row
    completed = {i for i, d in enumerate(depths) if d < 4}
    queue = deque(i for i, d in enumerate(depths) if d == 4)
    queued = set(queue)
    witness = None
    interrupted = None
    checked_centres = 0
    status = "RUNNING"
    while queue:
        if time.monotonic() >= deadline:
            status = "WALL_BOUND_REACHED"
            break
        source_id = queue.popleft()
        queued.remove(source_id)
        source = nodes[source_id]
        ports, grammar = source
        for digit in range(10):
            checked_centres += 1
            for tail, center in flush(ports, (), 2 * digit):
                if center == 0 and grammar_tail(grammar, tail) == 8:
                    witness = {"node": source_id, "source_pairs": depths[source_id],
                               "source_center": 2 * digit, "final_extra_pairs": tail,
                               "final_center": center, "final_grammar": 8}
                    status = "FULL_ODD_CENTRE_LOCAL_CONTROL_FOUND"
                    break
            if witness:
                break
        if witness:
            break
        children = physical.next12(source)
        for child_index, (target, a, y) in enumerate(children):
            if target not in index:
                if len(nodes) >= MAX_STATES:
                    interrupted = {"node": source_id, "next_child_index": child_index,
                                   "remaining_children": len(children) - child_index}
                    status = "STATE_BOUND_REACHED"
                    break
                index[target] = len(nodes)
                nodes.append(target)
                depths.append(depths[source_id] + 1)
                parents.append({"from": source_id, "to": index[target], "input": a, "output": y})
                queue.append(index[target])
                queued.add(index[target])
            edges.append({"from": source_id, "to": index[target], "input": a, "output": y})
        if interrupted:
            break
        completed.add(source_id)
    else:
        status = "CLOSED_FINITE_GRAPH_NO_ODD_CENTRE"
    if witness:
        path, i = [], witness["node"]
        while i:
            edge = parents[i]
            assert edge is not None
            path.append(edge)
            i = edge["from"]
        path.reverse()
        witness["path"] = path
        witness["source_prefix_pairs"] = [x["input"] for x in path]
        witness["target_emitted_pairs"] = [x["output"] for x in path]
        witness["m"] = len(path) - 2
        witness["m_at_least_four"] = len(path) >= 6
    report = {"status": status, "verification": "NUMERICAL_ONLY_PENDING_LEAN",
              "started_at_utc": started_utc, "finished_at_utc": datetime.now(timezone.utc).isoformat(),
              "limits": {"states": MAX_STATES, "wall_seconds": MAX_SECONDS},
              "seconds": time.monotonic() - started, "states": len(nodes), "edges": len(edges),
              "completed_nodes": len(completed), "frontier_nodes": len(queue),
              "checked_source_centres": checked_centres, "interrupted_expansion": interrupted,
              "source_center": "some (2*d), d in 0..9", "target_center": 0,
              "source_width": "2*m+5", "clock": list(physical.CLOCK),
              "target_half_word": "[11,11] ++ replicate m 0 ++ [11,11], m >= 4",
              "accepted_even_source_canClose_reused": False,
              "new_inverse_or_W3_graph": False, "native_processes": 0,
              "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "prefix_layers_sha256": hashlib.sha256((saved / "layers.json").read_bytes()).hexdigest(),
              "complete_exclusion_claimed": status == "CLOSED_FINITE_GRAPH_NO_ODD_CENTRE",
              "actual196_membership_claimed": False}
    output = ROOT / "twelve_odd_center_diagnostic"
    output.mkdir(exist_ok=True)
    for name, obj in [("nodes.json", nodes), ("edges.json", edges), ("depths.json", depths),
                      ("parents.json", parents), ("frontier.json", list(queue)),
                      ("completed.json", sorted(completed)), ("witness.json", witness),
                      ("report.json", report)]:
        (output / name).write_text(json.dumps(obj, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    if witness:
        print(json.dumps(witness, indent=2))


if __name__ == "__main__":
    main()
