#!/usr/bin/env python3
"""One depth-three SCC query over fibers of the saved depth-two SCC."""
from pathlib import Path
from collections import deque
from array import array
import gzip, hashlib, json, sys, time

QUERY = "issue481/8033583321"
PARENT_QUERY = "issue481/8032077470"
FRAMES_SHA = "dbef13cc82dd235f5fbf8181e94472743c65d0d8042abb6fb385120183f0947b"
PARENT_RESULT_SHA = "eb82996fd3122a244adb54bf09a19ca64f7c113178ce0d1532d60f8840daf863"
PARENT_MANIFEST_SHA = "f6f9824de45dcc130965da20c7213bc04abfa73199073d46f814735b74b3eb5f"
PARENT_CSR_SHA = "26355033957ce61de579a93c33c4d65435f158fb5729160c20f11b63ad297332"
PARENT_N = 219488
DEPTH = 3

def digest(data):
    return hashlib.sha256(data).hexdigest()

def canon(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()

def uints(raw, kind):
    values = array(kind)
    assert values.itemsize == {"I":4, "Q":8}[kind]
    values.frombytes(raw)
    if sys.byteorder != "little":
        values.byteswap()
    return values

def le_bytes(values, kind):
    result = array(kind, values)
    assert result.itemsize == {"I":4, "Q":8}[kind]
    if sys.byteorder != "little":
        result.byteswap()
    return result.tobytes()

def parent_id(row):
    t, x, y, z, d = row
    return t*722 + 2*(19*x+y) + (z+d)//10

def main():
    started = time.monotonic()
    candidate_path, export_path, frame_path, graph_path, out_path = sys.argv[1:]
    candidate_path, export_path, frame_path = map(Path, (candidate_path, export_path, frame_path))
    graph, out = Path(graph_path), Path(out_path)
    assert not out.exists(), "This refinement already has an output directory."
    out.mkdir(parents=True)
    candidate_raw, export_raw, frame_raw = (p.read_bytes() for p in (candidate_path, export_path, frame_path))
    candidates, exported, frames = map(json.loads, (candidate_raw, export_raw, frame_raw))
    assert digest(frame_raw) == FRAMES_SHA
    assert digest((graph/"result.json").read_bytes()) == PARENT_RESULT_SHA
    assert digest((graph/"files.json").read_bytes()) == PARENT_MANIFEST_SHA
    old_manifest = json.loads((graph/"files.json").read_bytes())
    for name, pin in old_manifest.items():
        assert Path(name).name == name
        raw = (graph/name).read_bytes()
        assert len(raw) == pin["bytes"] and digest(raw) == pin["sha256"]
    assert candidates["query"] == QUERY and candidates["depth"] == DEPTH
    assert candidates["parent_query"] == PARENT_QUERY and candidates["parent_depth"] == 2
    assert candidates["parent_frames_sha256"] == FRAMES_SHA
    assert candidates["parent_result_sha256"] == PARENT_RESULT_SHA
    assert candidates["parent_manifest_sha256"] == PARENT_MANIFEST_SHA
    rows = candidates["rows"]
    assert len(rows) == 78964 and rows == sorted(rows)
    assert len(rows) == len({tuple(row) for row in rows})
    for row in rows:
        assert len(row) == DEPTH+2 and all(type(x) is int for x in row)
        assert 0 <= row[0] < 304 and all(0 <= x < 19 for x in row[1:-1])
        assert row[-1] in (0, 1)
    assert exported["schema"] == 1 and exported["depth"] == DEPTH
    raw_rows = exported["rows"]
    assert exported["input_rows"] == len(rows) == len(raw_rows)
    assert all(len(values) == 8+DEPTH and all(type(x) is int and 0 <= x <= 18 for x in values) for values in raw_rows)
    (out/"RUN_ONCE.json").write_bytes(canon({
        "schema":1, "query":QUERY, "depth":DEPTH,
        "candidate_sha256":digest(candidate_raw), "export_sha256":digest(export_raw),
        "parent_frames_sha256":FRAMES_SHA, "parent_result_sha256":PARENT_RESULT_SHA,
        "scope":"one extra coefficient with the same projected carry; no repeated old export or SCC"
    })+b"\n")
    old_csr = gzip.decompress((graph/"edges_csr.bin.gz").read_bytes())
    assert digest(old_csr) == PARENT_CSR_SHA
    split = (PARENT_N+1)*8
    old_offsets = uints(old_csr[:split], "Q")
    old_edges = uints(old_csr[split:], "I")
    assert len(old_offsets) == PARENT_N+1 and len(old_edges) == 332842
    assert old_offsets[0] == 0 and old_offsets[-1] == len(old_edges)
    assert all(a <= b for a, b in zip(old_offsets, old_offsets[1:]))
    assert all(x < PARENT_N for x in old_edges)
    old_components = uints(gzip.decompress((graph/"scc_components.bin.gz").read_bytes()), "I")
    assert len(old_components) == PARENT_N
    projections = [parent_id(row) for row in rows]
    assert all(old_components[v] == 1 for v in projections)
    old_phase_rows = json.loads(gzip.decompress((graph/"cyclic_states.json.gz").read_bytes()))
    expected = sorted(
        [t,x,y,z,d]
        for phase in old_phase_rows for t,x,y,b in phase
        for z in range(19) for d in (0,1) if (z+d)//10 == b
    )
    assert expected == rows
    del expected
    clock = frames["clock"]
    tables = {tuple(tuple(p) for p in clock[t][1:]): table
              for t, table in zip(frames["representatives"], frames["tables"])}
    assert len(clock) == 304 and len(tables) == 40
    index = {tuple(row): i for i, row in enumerate(rows)}
    N = len(rows)
    adj, rev = [[] for _ in rows], [[] for _ in rows]
    counts = [0]*304
    for i, (row, values) in enumerate(zip(rows, raw_rows)):
        t, x, y, z, d = row
        projected_bit = (z+d)//10
        old_raw = tables[tuple(tuple(p) for p in clock[t][1:])][2*(19*x+y)+projected_bit]
        assert values[:10] == old_raw, "New raw row does not erase to the saved parent row"
        left, next_word = clock[t][6], clock[t][2]
        known = left+next_word
        assert len(left) in (0,1) and len(next_word) == 8
        if values[:len(known)] != known:
            continue
        observed = values[len(known):]
        assert len(observed) == DEPTH-len(left)
        target_cells = [observed] if not left else [observed+[last] for last in range(19)]
        parent_targets = old_edges[old_offsets[projections[i]]:old_offsets[projections[i]+1]]
        for cells in target_cells:
            for bit in (0,1):
                target = (((t+1)%304), *cells, bit)
                j = index.get(target)
                if j is None:
                    continue
                assert projections[j] in parent_targets, "New edge lacks its saved parent edge"
                adj[i].append(j)
                rev[j].append(i)
        assert len(adj[i]) == len(set(adj[i]))
        counts[t] += len(adj[i])
    reference = exported["reference"]
    assert len(reference) == 304
    ref = []
    for t, row in enumerate(reference):
        assert len(row) == DEPTH+2 and row[0] == t and row[1:-1] == clock[t][1][:DEPTH]
        assert row[-1] in (0,1) and tuple(row) in index
        ref.append(index[tuple(row)])
    assert all(ref[(t+1)%304] in adj[ref[t]] for t in range(304))
    offsets, edges = [0], []
    for targets in adj:
        edges.extend(targets)
        offsets.append(len(edges))
    assert sum(map(len,rev)) == len(edges) == sum(counts)
    edge_payload = le_bytes(offsets,"Q")+le_bytes(edges,"I")
    (out/"edges_csr.bin.gz").write_bytes(gzip.compress(edge_payload,mtime=0))
    (out/"vertices.json.gz").write_bytes(gzip.compress(canon(rows),mtime=0))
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
    phase_rows = [[] for _ in range(304)]
    for v,row in enumerate(rows):
        if cyclic[v]:
            phase_rows[row[0]].append(row)
    (out/"cyclic_states.json.gz").write_bytes(gzip.compress(canon(phase_rows),mtime=0))
    head_candidates = [v for v,row in enumerate(rows) if cyclic[v] and row[1] != reference[row[0]][1]]
    prefix_candidates = [v for v,row in enumerate(rows) if cyclic[v] and row[1:-1] != reference[row[0]][1:-1]]
    choices = head_candidates or prefix_candidates
    chosen = next((v for v in choices if rows[v][0] == 0), choices[0] if choices else None)
    witness = None
    if chosen is not None:
        c = component[chosen]
        first = next(u for u in adj[chosen] if component[u] == c)
        previous, queue = {first:None}, deque([first])
        while chosen not in previous:
            assert queue
            v = queue.popleft()
            for u in adj[v]:
                if component[u] == c and u not in previous:
                    previous[u] = v
                    queue.append(u)
        path, v = [chosen], chosen
        while previous[v] is not None:
            v = previous[v]
            path.append(v)
        path.reverse()
        closed = [chosen]+path
        assert closed[0] == closed[-1] and (len(closed)-1)%304 == 0
        body = closed[:-1]
        start = next(i for i,v in enumerate(body) if rows[v][0] == 0)
        body = body[start:]+body[:start]
        closed = body+[body[0]]
        assert all(v in adj[u] for u,v in zip(closed,closed[1:]))
        vertices = [rows[v] for v in closed]
        mismatches = [i for i,row in enumerate(vertices[:-1]) if row[1] != reference[row[0]][1]]
        witness = {
            "status":"COMPUTATIONAL_LIFTED_PREFIX_CYCLE_NOT_CAP",
            "query":QUERY, "depth":DEPTH, "edge_count":len(closed)-1,
            "laps":(len(closed)-1)//304, "vertices":vertices,
            "first_head_mismatch_indices":mismatches,
            "parent_graph_recomputed":False
        }
        (out/"nonreference_cycle.json").write_bytes(canon(witness)+b"\n")
    result = {
        "schema":1, "status":"COMPUTATIONAL_LIFT_QUERY_COMPLETE_NOT_LEAN_CENSUS",
        "query":QUERY, "depth":DEPTH, "parent_query":PARENT_QUERY,
        "candidate_sha256":digest(candidate_raw), "export_sha256":digest(export_raw),
        "parent_result_sha256":PARENT_RESULT_SHA, "parent_frames_sha256":FRAMES_SHA,
        "parent_filter_status":"SAVED_COMPUTATIONAL_SCC; universal conclusions require its finite certificate",
        "states_before":N, "edges":len(edges), "edge_counts_by_phase":counts,
        "csr_layout":{"offset_count":N+1,"offset_type":"uint64_le","target_type":"uint32_le",
                      "vertex":"index in vertices.json.gz"},
        "edges_uncompressed_sha256":digest(edge_payload),
        "pruned":removed, "retained_before_scc":N-removed,
        "scc_count":len(sizes), "cyclic_scc_sizes":sorted((s for s in sizes if s>1),reverse=True),
        "cyclic_states":sum(cyclic), "cyclic_counts_by_phase":list(map(len,phase_rows)),
        "root_states":phase_rows[0], "phase8_states":phase_rows[8],
        "every_cyclic_first_coefficient_reference":not head_candidates,
        "every_cyclic_displayed_prefix_reference":not prefix_candidates,
        "reference_304_edges_checked":True,
        "all_new_edges_project_to_saved_parent_edges":True,
        "old_exporter_invoked":False,"old_graph_reconstructed":False,"old_scc_recomputed":False,
        "nonreference_witness_edges":witness["edge_count"] if witness else None,
        "elapsed_seconds":time.monotonic()-started
    }
    (out/"result.json").write_bytes(json.dumps(result,indent=2).encode()+b"\n")
    manifest = {p.name:{"bytes":p.stat().st_size,"sha256":digest(p.read_bytes())}
                for p in out.iterdir() if p.is_file()}
    (out/"files.json").write_bytes(canon(manifest)+b"\n")
    print(json.dumps({k:result[k] for k in (
        "status","depth","states_before","edges","pruned","cyclic_states",
        "every_cyclic_first_coefficient_reference","every_cyclic_displayed_prefix_reference",
        "nonreference_witness_edges")}),flush=True)

if __name__ == "__main__":
    main()
