#!/usr/bin/env python3
"""Exact finite scout for the claimed three-layer nongrowth product.

This is computational evidence, not a Lean certificate. Each layer uses
the original InverseFibers.Local quotient equations and literal remainder
output. Adjacent columns share all three carry states. No decimal seed,
orbit, or whole-word realizability follows from the projected table.
"""
import hashlib
import json
from pathlib import Path


def unpack(state):
    return state % 4, (state // 4) % 4, state // 16


def local_image(a, p, q):
    return (a + p // 2) % 10 + (a + q % 2) % 10


def edge(a, p, q):
    ps, qs = unpack(p), unpack(q)
    images = [a]
    for left, right in zip(ps, qs):
        current = images[-1]
        if (current + left // 2) // 10 != right // 2:
            return None
        if (current + right % 2) // 10 != left % 2:
            return None
        images.append(local_image(current, left, right))
    return images if images[-1] <= 9 else None


def reachable(start, edges, reverse=False):
    seen, todo = {start}, [start]
    while todo:
        state = todo.pop()
        for a, p, q, images in edges:
            source, target = (q, p) if reverse else (p, q)
            if source == state and target not in seen:
                seen.add(target)
                todo.append(target)
    return sorted(seen)


def main():
    edges = []
    for a in range(19):
        for p in range(64):
            for q in range(64):
                images = edge(a, p, q)
                if images is not None:
                    edges.append([a, p, q, images])
    incoming = [sorted({a for a, p, q, _ in edges if q == state})
                for state in range(64)]
    outgoing = [sorted({a for a, p, q, _ in edges if p == state})
                for state in range(64)]
    pairs = sorted({(a, b) for state in range(64)
                    for a in incoming[state] for b in outgoing[state]})
    forward, backward = reachable(0, edges), reachable(0, edges, True)
    closed_states = sorted(set(forward) & set(backward))
    closed_edges = [e for e in edges if e[1] in closed_states
                    and e[2] in closed_states]
    closed_pairs = sorted({(a, b) for a, p, q, _ in closed_edges
                           for b, r, s, _ in closed_edges if q == r})
    result = {
        "status": "COMPUTATIONAL_ONLY_LEAN_CERTIFICATE_PENDING",
        "bounds": {"labels": [0, 18], "states": [0, 63],
                   "total_tested_triples": 19 * 64 * 64},
        "encoding": "p=p0+4*p1+16*p2; low(pr)=pr//2; high(pr)=pr%2",
        "predicate": "six original quotient guards; three literal images; last image<=9",
        "edge_count": len(edges), "edges": edges,
        "incoming_labels": incoming, "outgoing_labels": outgoing,
        "compatible_pair_count": len(pairs), "compatible_pairs": pairs,
        "excluded_pairs": [[a, b] for a in range(19) for b in range(19)
                           if (a, b) not in pairs],
        "reachable_from_zero": forward, "can_reach_zero": backward,
        "closed_zero_component": closed_states,
        "closed_zero_edges": closed_edges,
        "closed_zero_pair_count": len(closed_pairs),
        "closed_zero_pairs": closed_pairs,
        "closed_zero_first_edges": [e for e in closed_edges if e[1] == 0],
        "closed_zero_second_labels_after_one": sorted({b
            for a, p, q, _ in closed_edges if p == 0 and a == 1
            for b, r, s, _ in closed_edges if q == r}),
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    target = Path(__file__).with_name("graph.json")
    target.write_text(json.dumps(result, indent=2) + "\n")
    summary = {k: result[k] for k in (
        "status", "bounds", "edge_count", "compatible_pair_count",
        "excluded_pairs", "closed_zero_component", "closed_zero_pair_count",
        "closed_zero_first_edges", "closed_zero_second_labels_after_one")}
    summary["graph_sha256"] = hashlib.sha256(target.read_bytes()).hexdigest()
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
