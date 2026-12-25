#!/usr/bin/env python3
"""One reserved full304-clock two-column graph query; not a cap search."""
from pathlib import Path
from collections import deque, Counter
from array import array
import gzip
import hashlib
import json
import struct
import sys
import time

PHASES = 304
WIDTH = 19 * 19 * 2
N = PHASES * WIDTH

def digest(data):
    return hashlib.sha256(data).hexdigest()

def encode(t, x, y, b):
    return t * WIDTH + 2 * (19 * x + y) + b

def decode(v):
    t, q = divmod(v, WIDTH)
    q, b = divmod(q, 2)
    x, y = divmod(q, 19)
    return [t, x, y, b]

def canon(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":")).encode()

def le_bytes(values, kind):
    a = array(kind, values)
    assert a.itemsize == {"I": 4, "Q": 8}[kind]
    if sys.byteorder != "little":
        a.byteswap()
    return a.tobytes()

def main():
    started = time.monotonic()
    source = Path(sys.argv[1]).resolve()
    out = Path(sys.argv[2]).resolve()
    assert not out.exists(), "This diagnostic output already exists; do not repeat the query."
    out.mkdir(parents=True)
    raw = source.read_bytes()
    (out / "RUN_ONCE.json").write_bytes(canon({
        "schema": 1, "query": "issue481/8032077470",
        "input_sha256": digest(raw),
        "scope": "plain full304 two-column graph; arbitrary positive lap count; no OR or exterior filters"
    }) + b"\n")
    data = json.loads(raw)
    assert data["schema"] == 1
    clock = data["clock"]
    reps = data["representatives"]
    tables = data["tables"]
    reference = data["reference"]
    assert len(clock) == PHASES and len(reference) == PHASES
    assert len(reps) == len(set(reps)) == len(tables) > 0
    assert all(type(t) is int and 0 <= t < PHASES for t in reps)
    keys = []
    for t, row in enumerate(clock):
        assert len(row) == 7 and row[0] == [t]
        w, wnext, ports, hl0, hl1, left = row[1:]
        assert len(w) == len(wnext) == 8
        assert len(ports) == 2 and all(type(c) is int and 0 <= c <= 1 for c in ports)
        assert len(left) in (0, 1)
        assert len(hl0) == len(hl1) and len(hl0) in (0, 1)
        assert all(type(x) is int and 0 <= x <= 18 for part in (w, wnext, hl0, hl1, left) for x in part)
        keys.append(tuple(tuple(part) for part in row[1:]))
        assert wnext == clock[(t + 1) % PHASES][1], "Clock word seam mismatch"
    by_key = {}
    for t, table in zip(reps, tables):
        assert keys[t] not in by_key
        assert len(table) == WIDTH
        assert all(len(row) == 10 for row in table)
        assert all(type(x) is int and 0 <= x <= 18 for row in table for x in row)
        by_key[keys[t]] = table
    assert set(by_key) == set(keys)
    # Each raw output fixes two target cells on stationary crops. A moving
    # crop fixes only the first; all19 second cells and BOTH next bits remain.
    adj = [[] for _ in range(N)]
    rev = [[] for _ in range(N)]
    counts = []
    for t, row in enumerate(clock):
        left = row[6]
        known = left + row[2]
        assert len(known) in (8, 9)
        base_next = ((t + 1) % PHASES) * WIDTH
        edge_count = 0
        for q, values in enumerate(by_key[keys[t]]):
            if values[:len(known)] != known:
                continue
            observed = values[len(known):]
            assert len(observed) == 2 - len(left)
            x = observed[0]
            ys = [observed[1]] if not left else range(19)
            src = t * WIDTH + q
            targets = [base_next + 2 * (19 * x + y) + b for y in ys for b in (0, 1)]
            assert len(targets) == len(set(targets))
            adj[src] = targets
            for target in targets:
                rev[target].append(src)
            edge_count += len(targets)
        counts.append(edge_count)
    assert sum(map(len, adj)) == sum(map(len, rev)) == sum(counts)
    ref = []
    for t, row in enumerate(reference):
        assert len(row) == 4 and row[0] == t
        assert row[1:3] == clock[t][1][:2]
        assert type(row[3]) is int and row[3] in (0, 1)
        ref.append(encode(*row))
    assert all(ref[(t + 1) % PHASES] in adj[ref[t]] for t in range(PHASES))
    # Preserve the COMPLETE relation before pruning or SCC calculation.
    offsets = [0]
    edges = []
    for targets in adj:
        edges.extend(targets)
        offsets.append(len(edges))
    edge_payload = le_bytes(offsets, "Q") + le_bytes(edges, "I")
    (out / "edges_csr.bin.gz").write_bytes(gzip.compress(edge_payload, mtime=0))
    indeg = [len(xs) for xs in rev]
    outdeg = [len(xs) for xs in adj]
    live = bytearray(b"\x01") * N
    ranks = [0] * N
    directions = bytearray(N)
    queue = deque(v for v in range(N) if indeg[v] == 0 or outdeg[v] == 0)
    removed = 0
    while queue:
        v = queue.popleft()
        if not live[v]:
            continue
        assert indeg[v] == 0 or outdeg[v] == 0
        live[v] = 0
        removed += 1
        ranks[v] = removed
        directions[v] = 0 if outdeg[v] == 0 else 1
        for u in adj[v]:
            if live[u]:
                indeg[u] -= 1
                if indeg[u] == 0:
                    queue.append(u)
        for u in rev[v]:
            if live[u]:
                outdeg[u] -= 1
                if outdeg[u] == 0:
                    queue.append(u)
    for v in range(N):
        if ranks[v]:
            neighbors = adj[v] if directions[v] == 0 else rev[v]
            assert all(0 < ranks[u] < ranks[v] for u in neighbors)
    pruning_payload = le_bytes(ranks, "I") + bytes(directions)
    (out / "pruning_certificate.bin.gz").write_bytes(gzip.compress(pruning_payload, mtime=0))
    # Source/sink trimming alone is NOT a cycle test: directed connectors
    # may survive. Compute exact SCCs on the remaining graph.
    seen = bytearray(N)
    finish = []
    for root in range(N):
        if not live[root] or seen[root]:
            continue
        seen[root] = 1
        stack = [(root, 0)]
        while stack:
            v, i = stack[-1]
            while i < len(adj[v]) and (not live[adj[v][i]] or seen[adj[v][i]]):
                i += 1
            if i == len(adj[v]):
                finish.append(v)
                stack.pop()
            else:
                stack[-1] = (v, i + 1)
                u = adj[v][i]
                seen[u] = 1
                stack.append((u, 0))
    assert len(finish) == N - removed
    component = [-1] * N
    sizes = []
    for root in reversed(finish):
        if component[root] != -1:
            continue
        c = len(sizes)
        component[root] = c
        stack = [root]
        size = 0
        while stack:
            v = stack.pop()
            size += 1
            for u in rev[v]:
                if live[u] and component[u] == -1:
                    component[u] = c
                    stack.append(u)
        sizes.append(size)
    for v in range(N):
        if live[v]:
            assert component[v] >= 0
            assert all(not live[u] or component[v] <= component[u] for u in adj[v])
    # Preserve SCC membership as well as the pruning certificate. Removed
    # vertices have code0; retained component c has code(c+1).
    component_payload = le_bytes((c + 1 for c in component), "I")
    (out / "scc_components.bin.gz").write_bytes(gzip.compress(component_payload, mtime=0))
    (out / "scc_sizes.json").write_bytes(canon(sizes) + b"\n")
    cyclic = bytearray(N)
    for v in range(N):
        if live[v] and (sizes[component[v]] > 1 or v in adj[v]):
            cyclic[v] = 1
    assert all(cyclic[v] for v in ref)
    phase_rows = [[decode(v) for v in range(t * WIDTH, (t + 1) * WIDTH) if cyclic[v]] for t in range(PHASES)]
    (out / "cyclic_states.json.gz").write_bytes(gzip.compress(canon(phase_rows), mtime=0))
    # Preserve one explicit NONREFERENCE cyclic witness if one exists.
    candidates = [v for v in range(N) if cyclic[v] and decode(v)[1:3] != reference[decode(v)[0]][1:3]]
    chosen = next((v for v in candidates if v < WIDTH), candidates[0] if candidates else None)
    witness = None
    if chosen is not None:
        c = component[chosen]
        first = next(u for u in adj[chosen] if component[u] == c)
        prev = {first: None}
        queue = deque([first])
        while chosen not in prev:
            assert queue
            v = queue.popleft()
            for u in adj[v]:
                if component[u] == c and u not in prev:
                    prev[u] = v
                    queue.append(u)
        path = [chosen]
        v = chosen
        while prev[v] is not None:
            v = prev[v]
            path.append(v)
        path.reverse()
        vertices = [chosen] + path
        assert vertices[0] == vertices[-1]
        assert all(v in adj[u] for u, v in zip(vertices, vertices[1:]))
        assert (len(vertices) - 1) % PHASES == 0
        witness = {"status": "COMPUTATIONAL_PREFIX_CYCLE_NOT_CAP",
            "edge_count": len(vertices) - 1,
            "laps": (len(vertices) - 1) // PHASES,
            "vertices": [decode(v) for v in vertices]}
        (out / "nonreference_cycle.json").write_bytes(canon(witness) + b"\n")
    summary = {
        "schema": 1, "status": "COMPUTATIONAL_QUERY_COMPLETE_NOT_LEAN_CENSUS",
        "query": "issue481/8032077470", "input_sha256": digest(raw),
        "states_before": N, "unique_frame_keys": len(reps),
        "edges": len(edges), "edge_counts_by_phase": counts,
        "edges_uncompressed_sha256": digest(edge_payload),
        "csr_layout": {"offset_count": N + 1, "offset_type": "uint64_le", "target_type": "uint32_le",
            "vertex": "t*722+2*(19*x+y)+b"},
        "pruned": removed, "retained_before_scc": N - removed,
        "scc_count": len(sizes),
        "scc_component_layout": "N uint32_le values; 0=pruned; component ID+1 otherwise",
        "cyclic_scc_sizes": sorted((s for s in sizes if s > 1), reverse=True),
        "cyclic_states": sum(cyclic),
        "cyclic_counts_by_phase": [len(rows) for rows in phase_rows],
        "root_states": phase_rows[0], "phase8_states": phase_rows[8],
        "root_first_coefficients": sorted({r[1] for r in phase_rows[0]}),
        "root_second_coefficients": sorted({r[2] for r in phase_rows[0]}),
        "every_cyclic_first_coefficient_reference": all(decode(v)[1] == reference[decode(v)[0]][1] for v in range(N) if cyclic[v]),
        "every_cyclic_first_two_coefficients_reference": not candidates,
        "reference_304_edges_checked": True,
        "nonreference_witness_edges": witness["edge_count"] if witness else None,
        "elapsed_seconds": time.monotonic() - started
    }
    (out / "result.json").write_bytes(json.dumps(summary, indent=2).encode() + b"\n")
    manifest = {p.name: {"bytes": p.stat().st_size, "sha256": digest(p.read_bytes())}
        for p in out.iterdir() if p.is_file()}
    (out / "files.json").write_bytes(canon(manifest) + b"\n")
    print(json.dumps({k: summary[k] for k in ("status", "states_before", "edges", "pruned", "cyclic_states", "every_cyclic_first_coefficient_reference", "every_cyclic_first_two_coefficients_reference", "nonreference_witness_edges")}), flush=True)

if __name__ == "__main__":
    main()
