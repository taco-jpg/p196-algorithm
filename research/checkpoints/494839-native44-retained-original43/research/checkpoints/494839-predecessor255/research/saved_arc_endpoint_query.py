"""One new entry/end query over an existing, immutable transition catalogue."""
from pathlib import Path
from collections import deque
import hashlib
import json
import time

ROOT = Path(__file__).resolve().parents[1]
CATALOGUE = ROOT / 'reused_incoming_catalogue' / 'CATALOGUE.json'
OUT = ROOT / 'research' / 'saved_arc_endpoint_result.json'
LOCK = ROOT / 'research' / 'saved_arc_endpoint_started.json'
EXPECTED = 'c8bc4d1c1458accfaae28695d1c45b71f1e549b4165dcd248672d49d32644a0a'
ENTRY = (0, 1, 0, 0, 1, 1, 9)
ENDS = {'0': (0, 0, 0, 0, 1, 1, 8),
        '80': (1, 1, 1, 1, 1, 1, 5),
        '160': (1, 1, 0, 0, 0, 0, 2)}

def main():
    if OUT.exists() or LOCK.exists():
        raise SystemExit('Refusing to repeat this query; read its saved result or interruption record.')
    raw = CATALOGUE.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == EXPECTED
    data = json.loads(raw)
    assert data['state_fields'] == ['lowA', 'highA', 'lowB', 'highB', 'lowC', 'highC', 'previous_high_digit_B']
    assert data['transition_fields'][:5] == ['from', 'to', 'A_i', 'B_i', 'C_i_minus_1']
    states = [tuple(s) for s in data['states']]
    index = {s: i for i, s in enumerate(states)}
    assert len(index) == len(states) == 640
    LOCK.write_text(json.dumps({'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                               'catalogue_sha256': EXPECTED, 'entry': ENTRY, 'ends': ENDS,
                               'started_unix': time.time()}, indent=2) + '\n')
    adjacent = [[] for _ in states]
    for number, edge in enumerate(data['transitions']):
        adjacent[edge[0]].append((number, edge))
    start = index[ENTRY]
    queue, parent = deque([start]), {start: None}
    while queue:
        u = queue.popleft()
        for number, edge in adjacent[u]:
            v = edge[1]
            if v not in parent:
                parent[v] = (u, number)
                queue.append(v)
    results = {}
    for base, target in ENDS.items():
        v = index[target]
        if v not in parent:
            results[base] = {'reachable': False, 'target': target}
            continue
        numbers = []
        while v != start:
            u, number = parent[v]
            numbers.append(number)
            v = u
        numbers.reverse()
        edges = [data['transitions'][n] for n in numbers]
        results[base] = {'reachable': True, 'target': target, 'length': len(edges),
                         'edge_indices': numbers, 'edges': edges,
                         'states': [ENTRY] + [states[e[1]] for e in edges]}
    answer = {'status': 'COMPLETE', 'question': 'New nonadvancing shifted phase5/6/7 entry to scalar endpoints',
              'catalogue_git_blob': '74bd2a35fbf4e69b47bd238aa3f4a4a953ae2d72',
              'catalogue_sha256': EXPECTED, 'entry': ENTRY, 'endpoints': results,
              'reachable_state_indices': sorted(parent), 'reachable_states': len(parent),
              'entry_self_loops': [e for _, e in adjacent[start] if e[1] == start],
              'transition_generation_calls': 0, 'old_query_replays': 0,
              'verification': 'Computational diagnostic only; no full caps or P196 claim.'}
    OUT.write_text(json.dumps(answer, indent=2) + '\n')
    print(json.dumps({k: answer[k] for k in ['status', 'reachable_states', 'entry_self_loops']}))
    print(json.dumps({b: {k: v[k] for k in v if k not in ['edges', 'states', 'edge_indices']}
                      for b, v in results.items()}))

if __name__ == '__main__':
    main()
