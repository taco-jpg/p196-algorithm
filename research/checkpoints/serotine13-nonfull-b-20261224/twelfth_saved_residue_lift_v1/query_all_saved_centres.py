"""All saved-node closures with normalized residue and capped depth.

Only saved edge IDs produce ordinary successors. The original centre flush is
reused to test stored port tuples; no next12/feed expansion is permitted.
Numerical only, with Lean specifications preserved separately.
"""
from pathlib import Path
from datetime import datetime, timezone
from collections import deque, defaultdict
import gzip, hashlib, importlib.util, json, time

ROOT = Path(__file__).resolve().parent
DATA = ROOT.parent / "p196_twelfth_recovery"
GRAPH = DATA / "reconstructed_graph"
OUT = ROOT / "result"
MAX_STATES = 500000
MAX_SECONDS = 30
MIN_PAIRS = 14
INPUT_COMMIT = "54f22b59e6bdc4c635b79adf703e841020b385dd"
NODES_SHA = "52bc7b83c9a4d3deaa4d512334e7dd0955f832a0d2420d69e09f55f0b8ee5d24"
EDGES_SHA = "d132a7fa374548469ed1fc7bd2707e688ceef6c4e09a8a85f81c9212d9e90616"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def read(name):
    return json.loads(gzip.decompress((GRAPH / (name + ".json.gz")).read_bytes()))

def dump_gz(name, obj):
    data = (json.dumps(obj, separators=(",", ":")) + "\n").encode()
    (OUT / (name + ".json.gz")).write_bytes(gzip.compress(data, mtime=0))

def forbidden(*args, **kwargs):
    raise RuntimeError("Ordinary physical graph expansion is forbidden in this query")

def path_to(index, parents, edges):
    result = []
    while parents[index] is not None:
        previous, edge_id = parents[index]
        result.append({"edge_id": edge_id, **edges[edge_id]})
        index = previous
    return list(reversed(result))

def arithmetic_control(state, digit, path):
    half = [e["input"] for e in path]
    centre = 2 * digit
    digits = [min(a,9) for a in half] + [digit] + [
        a-min(a,9) for a in reversed(half)]
    coefficients = half + [centre] + list(reversed(half))
    seed = sum(a * 10 ** i for i,a in enumerate(digits))
    values = [seed]
    for _ in range(13):
        values.append(values[-1] + int(str(values[-1])[::-1]))
    widths = [len(str(n)) for n in values]
    carries = [widths[j+1]-widths[j] for j in range(13)]
    columns = [[int(a)+int(b) for a,b in zip(str(n)[::-1],str(n))] for n in values]
    m = len(half)-2
    target_half = [11,11]+[0]*m+[11,11]
    residue = 0
    for a in half:
        residue = (-residue-a)%11
    palindromes = [j for j,n in enumerate(values) if str(n)==str(n)[::-1]]
    q = {
        "status": "SAVED_EDGE_CONTROL_NUMERICAL_PENDING_LEAN",
        "node": state[0], "normalized_residue": state[1], "depth_cap": state[2],
        "m": m, "source_half": half, "source_center": centre,
        "source_coefficients": coefficients, "source_digits_little_endian": digits,
        "seed": str(seed), "orbit": [str(n) for n in values],
        "widths": widths, "carries": carries, "coefficient_rows": columns,
        "residues_mod11": [n%11 for n in values],
        "residues_mod9": [n%9 for n in values],
        "palindrome_indices": palindromes, "path": path,
        "checks": {
            "m_at_least_twelve": m >= 12,
            "source_canonical_width": widths[0] == 2*m+5,
            "source_coefficients_exact": columns[0] == coefficients,
            "clock_exact": carries[:12] == [1,0,0,1,0,0,0,1,1,0,0,0],
            "source_mod11_zero": seed%11 == 0,
            "source_residue_recurrence_exact": residue == state[1],
            "source_residue_center_zero": (residue+digit)%11 == 0,
            "final_B_word_exact": columns[12] == target_half+[0]+list(reversed(target_half)),
            "final_width": widths[12] == 2*m+9,
            "next_carry_one": carries[12] == 1,
            "next_palindrome": str(values[13]) == str(values[13])[::-1],
        },
        "actual196_membership_claimed": False,
    }
    q["all_recorded_checks_pass"] = all(q["checks"].values())
    return q

def main():
    OUT.mkdir(parents=True, exist_ok=True)
    assert not (OUT / "started.json").exists(), "No automatic second query"
    started_at = datetime.now(timezone.utc).isoformat()
    began = time.monotonic()
    deadline = began + MAX_SECONDS
    (OUT / "started.json").write_text(json.dumps({
        "started_at_utc": started_at, "script_sha256": digest(Path(__file__)),
        "limits": {"augmented_states": MAX_STATES, "wall_seconds": MAX_SECONDS},
        "native_processes": 0,
    },indent=2)+"\n")
    assert digest(GRAPH/"nodes.json.gz") == NODES_SHA
    assert digest(GRAPH/"edges.json.gz") == EDGES_SHA
    nodes,edges = read("nodes"),read("edges")
    assert (len(nodes),len(edges)) == (16055,25526)
    helper = DATA/"original_5000"/"explore_twelfth_odd_center.py"
    assert digest(helper) == "f2c714cb32c42457e7db73a6dc2bc60bd87a9a017c7223a459e0d90e808c2053"
    spec = importlib.util.spec_from_file_location("preserved_centre_helper",helper)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod.physical.next12 = forbidden
    mod.physical.feed = forbidden
    closures = [[] for _ in nodes]
    centre_checks = 0
    status = "RUNNING_CENTRE_CHECKS"
    next_centre = None
    completed_centre_nodes = 0
    for node_id,(raw_ports,grammar) in enumerate(nodes):
        if grammar != 6:
            completed_centre_nodes += 1
            continue
        ports = tuple(tuple(p) for p in raw_ports)
        for digit in range(10):
            if time.monotonic() >= deadline:
                next_centre = {"node":node_id,"digit":digit}
                status = "WALL_BOUND_DURING_CENTRE_CHECKS"
                break
            centre_checks += 1
            if ((11,11),0) in mod.flush(ports,(),2*digit):
                closures[node_id].append(digit)
        if next_centre is not None:
            break
        completed_centre_nodes += 1
    else:
        status = "RUNNING_SAVED_EDGE_LIFT"
    adjacency = defaultdict(list)
    for edge_id,e in enumerate(edges):
        adjacency[e["from"]].append(edge_id)
    states = [(0,0,0)]
    index = {states[0]:0}
    parents = [None]
    queue = deque([0])
    processed = []
    transitions = []
    interrupted = None
    witness = None
    short_witnesses = []
    if status == "RUNNING_SAVED_EDGE_LIFT":
        while queue:
            if time.monotonic() >= deadline:
                status = "WALL_BOUND_DURING_SAVED_EDGE_LIFT"
                break
            source_id = queue.popleft()
            node,residue,depthcap = states[source_id]
            for digit in closures[node]:
                if (residue+digit)%11 == 0:
                    if depthcap == MIN_PAIRS:
                        path = path_to(source_id,parents,edges)
                        witness = arithmetic_control(states[source_id],digit,path)
                        witness["augmented_state_id"] = source_id
                        status = "SAVED_EDGE_MOD11_ZERO_CONTROL_M_AT_LEAST12"
                        break
                    short_witnesses.append({"augmented_state_id":source_id,"digit":digit})
            if witness:
                break
            for edge_offset,edge_id in enumerate(adjacency[node]):
                e = edges[edge_id]
                nxt = (e["to"],(-residue-e["input"])%11,min(MIN_PAIRS,depthcap+1))
                if nxt not in index:
                    if len(states) >= MAX_STATES:
                        interrupted = {"augmented_state_id":source_id,
                                       "next_adjacency_offset":edge_offset,
                                       "saved_edge_id":edge_id}
                        status = "AUGMENTED_STATE_BOUND"
                        break
                    index[nxt] = len(states)
                    states.append(nxt)
                    parents.append([source_id,edge_id])
                    queue.append(index[nxt])
                transitions.append([source_id,index[nxt],edge_id])
            if interrupted:
                break
            processed.append(source_id)
        else:
            status = "ALL_SAVED_EDGES_CLOSED_NO_QUALIFYING_CENTRE"
    closing = [{"node":i,"digits":ds} for i,ds in enumerate(closures) if ds]
    report = {
        "status": status, "verification": "NUMERICAL_ONLY_PENDING_LEAN",
        "input_commit": INPUT_COMMIT, "nodes_sha256":NODES_SHA,"edges_sha256":EDGES_SHA,
        "started_at_utc":started_at,"finished_at_utc":datetime.now(timezone.utc).isoformat(),
        "seconds":time.monotonic()-began,
        "limits":{"augmented_states":MAX_STATES,"wall_seconds":MAX_SECONDS},
        "saved_physical_nodes":len(nodes),"saved_physical_edges":len(edges),
        "completed_centre_nodes":completed_centre_nodes,"centre_digit_checks":centre_checks,
        "closing_nodes":closing,"next_centre_check":next_centre,
        "augmented_states":len(states),"processed_augmented_states":len(processed),
        "augmented_transitions":len(transitions),"open_augmented_frontier":len(queue),
        "interrupted_expansion":interrupted,"short_zero_residue_controls":short_witnesses,
        "minimum_source_pairs":MIN_PAIRS,"minimum_m":12,
        "residue_update":"(-r-a) mod11","centre_condition":"(r+d) mod11 = 0",
        "new_physical_states":0,"new_physical_edges":0,
        "ordinary_next12_or_feed_calls":0,
        "centre_buffer_arithmetic_reused":"original finish_layer/flush on saved port tuples",
        "native_processes":0,"physical_graph_closed":False,
        "actual196_membership_claimed":False,
        "script_sha256":digest(Path(__file__)),
    }
    for name,obj in [
        ("closing_digits",closures),("augmented_states",states),("augmented_parents",parents),
        ("augmented_transitions",transitions),("augmented_processed",processed),
        ("augmented_frontier",list(queue)),("interrupted_expansion",interrupted),
    ]:
        dump_gz(name,obj)
    (OUT/"report.json").write_text(json.dumps(report,indent=2)+"\n")
    (OUT/"witness.json").write_text(json.dumps(witness,indent=2)+"\n")
    print(json.dumps(report,indent=2))
    if witness:
        print(json.dumps({k:v for k,v in witness.items() if k not in ["coefficient_rows","path","source_coefficients","source_digits_little_endian"]},indent=2))
        assert witness["all_recorded_checks_pass"]
    assert next_centre is None or status.startswith("WALL_BOUND")


if __name__ == "__main__":
    main()
