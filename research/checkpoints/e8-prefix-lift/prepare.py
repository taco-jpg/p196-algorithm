#!/usr/bin/env python3
"""Prepare the depth-three fiber domain from the saved depth-two SCC."""
from pathlib import Path
from array import array
import gzip, hashlib, json, sys

QUERY = "issue481/8033583321"
PARENT_QUERY = "issue481/8032077470"
FRAMES_SHA = "dbef13cc82dd235f5fbf8181e94472743c65d0d8042abb6fb385120183f0947b"
RESULT_SHA = "eb82996fd3122a244adb54bf09a19ca64f7c113178ce0d1532d60f8840daf863"
MANIFEST_SHA = "f6f9824de45dcc130965da20c7213bc04abfa73199073d46f814735b74b3eb5f"
PARENT_N = 219488
PARENT_EDGES = 332842
DEPTH = 3

def digest(data):
    return hashlib.sha256(data).hexdigest()

def canon(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()

def uints(raw, kind):
    a = array(kind)
    assert a.itemsize == {"I": 4, "Q": 8}[kind]
    a.frombytes(raw)
    if sys.byteorder != "little":
        a.byteswap()
    return a

def main():
    frames_path = Path(sys.argv[1]).resolve()
    graph = Path(sys.argv[2]).resolve()
    out = Path(sys.argv[3]).resolve()
    assert not out.exists(), "Preserve the existing preparation."
    out.mkdir(parents=True)
    frames_raw = frames_path.read_bytes()
    assert digest(frames_raw) == FRAMES_SHA
    frames = json.loads(frames_raw)
    manifest_raw = (graph/"files.json").read_bytes()
    result_raw = (graph/"result.json").read_bytes()
    assert digest(manifest_raw) == MANIFEST_SHA
    assert digest(result_raw) == RESULT_SHA
    manifest = json.loads(manifest_raw)
    for name, pin in manifest.items():
        assert Path(name).name == name
        p = graph/name
        assert p.is_file() and not p.is_symlink()
        raw = p.read_bytes()
        assert len(raw) == pin["bytes"] and digest(raw) == pin["sha256"]
    result = json.loads(result_raw)
    assert result["query"] == PARENT_QUERY and result["input_sha256"] == FRAMES_SHA
    assert result["states_before"] == PARENT_N and result["edges"] == PARENT_EDGES
    assert result["cyclic_states"] == 4156 and result["cyclic_scc_sizes"] == [4156]
    assert result["scc_count"] == 1
    phases = json.loads(gzip.decompress((graph/"cyclic_states.json.gz").read_bytes()))
    components = uints(gzip.decompress((graph/"scc_components.bin.gz").read_bytes()), "I")
    sizes = json.loads((graph/"scc_sizes.json").read_bytes())
    assert len(components) == PARENT_N and sizes == [4156]
    assert len(phases) == 304 and len(frames["clock"]) == 304
    parent_ids = set()
    rows = []
    for t, phase in enumerate(phases):
        assert phase == sorted(phase)
        for state in phase:
            assert len(state) == 4 and state[0] == t
            _, x, y, bit = state
            assert all(type(v) is int for v in state)
            assert 0 <= x < 19 and 0 <= y < 19 and bit in (0, 1)
            old_id = t*722 + 2*(19*x+y) + bit
            assert old_id not in parent_ids and components[old_id] == 1
            parent_ids.add(old_id)
            fiber = [(z, d) for z in range(19) for d in (0, 1) if (z+d)//10 == bit]
            assert len(fiber) == 19
            rows.extend([t, x, y, z, d] for z, d in fiber)
    assert parent_ids == {i for i, c in enumerate(components) if c != 0}
    assert len(parent_ids) == 4156
    rows.sort()
    assert len(rows) == 78964 == len({tuple(row) for row in rows})
    payload = {
        "schema": 1, "query": QUERY, "depth": DEPTH,
        "parent_query": PARENT_QUERY, "parent_depth": 2,
        "parent_result_sha256": RESULT_SHA,
        "parent_frames_sha256": FRAMES_SHA,
        "parent_manifest_sha256": MANIFEST_SHA,
        "rows": rows
    }
    raw = canon(payload) + b"\n"
    (out/"candidates.json").write_bytes(raw)
    receipt = {
        "schema": 1, "status": "SAVED_PARENT_FIBER_PREPARATION_COMPLETE",
        "query": QUERY, "depth": DEPTH, "parent_cyclic_states": 4156,
        "fiber_size_per_parent": 19, "candidate_count": len(rows),
        "candidate_sha256": digest(raw), "parent_frames_sha256": FRAMES_SHA,
        "parent_result_sha256": RESULT_SHA, "parent_manifest_sha256": MANIFEST_SHA,
        "old_exporter_invoked": False, "old_graph_reconstructed": False,
        "old_scc_recomputed": False,
        "parent_filter_status": "COMPUTATIONAL_SCC_MEMBERSHIP_NOT_LEAN_CENSUS",
        "scope": "Preparation only; new exporter and graph probe have not run."
    }
    (out/"preparation.json").write_bytes(canon(receipt)+b"\n")
    print(json.dumps(receipt), flush=True)

if __name__ == "__main__":
    main()
