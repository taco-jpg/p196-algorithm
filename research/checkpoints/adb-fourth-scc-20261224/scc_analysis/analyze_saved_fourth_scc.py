#!/usr/bin/env python3
"""Analyze SCCs of the frozen fourth_graph.json; never generate graph edges."""
from __future__ import annotations

import argparse
import hashlib
import heapq
import json
from pathlib import Path


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def write_json(path: Path, value: object) -> str:
    data = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    path.write_bytes(data)
    return sha(data)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--graph", type=Path, required=True)
    ap.add_argument("--manifest", type=Path, required=True)
    ap.add_argument("--output", type=Path, required=True)
    args = ap.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    intent = args.output / "SCC_ANALYSIS_INTENT.json"
    with intent.open("x") as f:
        json.dump({"operation": "saved-fourth-graph-scc-only", "status": "started",
                   "graph": str(args.graph), "no_edge_generation": True}, f)
        f.write("\n")

    graph_bytes = args.graph.read_bytes()
    graph_sha = sha(graph_bytes)
    manifest = json.loads(args.manifest.read_text())
    declared = manifest.get("fourth_graph.json")
    expected = declared.get("sha256") if isinstance(declared, dict) else declared
    assert expected == graph_sha, (expected, graph_sha)
    g = json.loads(graph_bytes)
    vertices = [tuple(v) for v in g["vertices"]]
    edges = [(tuple(u), tuple(v)) for u, v in g["edges"]]
    assert len(vertices) == len(set(vertices))
    assert len(edges) == len(set(edges))
    position = {v: i for i, v in enumerate(vertices)}
    adj = [[] for _ in vertices]
    rev = [[] for _ in vertices]
    indexed_edges = []
    for ordinal, (u, v) in enumerate(edges):
        a, b = position[u], position[v]
        adj[a].append(b)
        rev[b].append(a)
        indexed_edges.append([ordinal, a, b])
    for row in adj + rev:
        row.sort()

    # Iterative Kosaraju, using only the saved adjacency.
    seen = set()
    finish = []
    for root in range(len(vertices)):
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, 0)]
        while stack:
            u, j = stack[-1]
            if j == len(adj[u]):
                finish.append(u)
                stack.pop()
            else:
                v = adj[u][j]
                stack[-1] = (u, j + 1)
                if v not in seen:
                    seen.add(v)
                    stack.append((v, 0))
    seen.clear()
    components = []
    for root in reversed(finish):
        if root in seen:
            continue
        seen.add(root)
        component = []
        stack = [root]
        while stack:
            u = stack.pop()
            component.append(u)
            for v in rev[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        components.append(sorted(component))
    components.sort(key=lambda c: c[0])
    component_of = [0] * len(vertices)
    for c, members in enumerate(components):
        for v in members:
            component_of[v] = c

    component_edges = sorted({(component_of[a], component_of[b])
                              for _, a, b in indexed_edges
                              if component_of[a] != component_of[b]})
    succ = [[] for _ in components]
    indegree = [0] * len(components)
    for a, b in component_edges:
        succ[a].append(b)
        indegree[b] += 1
    queue = [c for c, degree in enumerate(indegree) if degree == 0]
    heapq.heapify(queue)
    order = []
    while queue:
        c = heapq.heappop(queue)
        order.append(c)
        for d in succ[c]:
            indegree[d] -= 1
            if indegree[d] == 0:
                heapq.heappush(queue, d)
    assert len(order) == len(components)
    topological_rank = [0] * len(components)
    for rank, c in enumerate(order):
        topological_rank[c] = rank
    self_loops = {a for _, a, b in indexed_edges if a == b}
    cyclic_components = {c for c, members in enumerate(components)
                         if len(members) > 1 or members[0] in self_loops}
    cyclic_vertices = {v for c in cyclic_components for v in components[c]}
    ranks = [topological_rank[component_of[v]] for v in range(len(vertices))]
    assert all(ranks[a] <= ranks[b] for _, a, b in indexed_edges)
    assert all(ranks[a] != ranks[b] or a in cyclic_vertices
               for _, a, b in indexed_edges)
    out_dead = {tuple(row[:3]) for row in g["out"]}
    in_dead = {tuple(row[:3]) for row in g["in"]}
    prior_support = {i for i, v in enumerate(vertices)
                     if v not in out_dead and v not in in_dead}
    assert cyclic_vertices <= prior_support
    removed = sorted(prior_support - cyclic_vertices)

    certificate = {
        "schema": "p196-fourth-saved-scc-certificate-v1",
        "status": "COMPUTATIONAL_ONLY_LEAN_PENDING",
        "source_graph_sha256": graph_sha,
        "vertices": vertices,
        "original_indexed_edges": indexed_edges,
        "components": [{"id": c, "members": members,
                         "rank": topological_rank[c],
                         "cyclic": c in cyclic_components}
                        for c, members in enumerate(components)],
        "component_edges": component_edges,
        "vertex_component": component_of,
        "vertex_rank": ranks,
        "cyclic_vertex_indices": sorted(cyclic_vertices),
        "prior_support_indices": sorted(prior_support),
        "newly_removed_indices": removed,
        "newly_removed_triples": [vertices[i] for i in removed],
    }
    certificate_sha = write_json(args.output / "fourth_scc_certificate.json", certificate)
    summary = {
        "status": "COMPUTATIONAL_ONLY_LEAN_PENDING",
        "source_graph": str(args.graph), "source_graph_sha256": graph_sha,
        "certificate_sha256": certificate_sha,
        "script_sha256": sha(Path(__file__).read_bytes()),
        "vertices": len(vertices), "edges": len(edges),
        "components": len(components),
        "cyclic_components": len(cyclic_components),
        "cyclic_component_sizes": sorted((len(components[c]) for c in cyclic_components), reverse=True),
        "prior_two_sided_support": len(prior_support),
        "directed_cycle_support": len(cyclic_vertices),
        "newly_removed": len(removed),
        "max_topological_rank": max(ranks),
        "monotone_on_every_saved_edge": True,
        "equal_rank_edge_source_cyclic": True,
        "new_graph_generation": False, "physical_queries": 0,
        "Lean_executions": 0,
        "scope": "Necessary directed-cycle support in saved relaxed fourth-coordinate graph only. No physical realization or P196 verdict.",
    }
    write_json(args.output / "SUMMARY.json", summary)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
