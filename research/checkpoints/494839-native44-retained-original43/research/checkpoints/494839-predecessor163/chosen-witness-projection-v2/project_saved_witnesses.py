"""Project saved positive witnesses only; no search, new alternatives, or pruning."""
import hashlib
import json
from collections import Counter
from pathlib import Path

ROOT = Path('/workspace/scratch/494839441414')
OUT = ROOT / 'root_terminal_witness_projection'
SPECS = {
    'third': ('root_third_column_execution/RESULT_DATA.json', '178c001ffe5daaee40e45d1480488d3a064fe692'),
    'flat': ('frontier_third_column_preparation/inputs/flat.json', 'd28845cb5f2c91f06c0fdbfc08d9fdc8d7f2c5ee'),
    'left': ('frontier_third_column_preparation/inputs/left_rows.json', '6ba9acb587cbd702e2878e95b274ec4360847304'),
    'late': ('root_third_terminal65_execution/RESULT_DATA.json', '40ec074f5705101cd743dfc6f6fa448c062cd4d9'),
}

def pin(data):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
            'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}

data, inputs = {}, {}
for name, (path, sha) in SPECS.items():
    raw = (ROOT / path).read_bytes()
    p = pin(raw)
    assert p['git_blob'] == sha, (name, 'input identity')
    data[name] = json.loads(raw)
    inputs[name] = {'path': path, 'pin': p}

third, flat, left, late = (data[k] for k in ('third', 'flat', 'left', 'late'))
assert third['complete'] and late['complete']
stages = {s['phase']: s for s in flat['source_stages']}
memo = {s['phase']: {(r[0], r[1], r[2]): r[3:] for r in s['entries']} for s in third['levels']}
edges = {t: {(i, c): j for i, c, j in stages[t+1]['edges']} for t in range(25, 53)}
terminal = {tuple(r['root']): r for r in late['roots']}
assert len(terminal) == 219

def norm(row, carry):
    for a in row:
        carry = (a + carry) // 10
    return carry

def chosen_step(t, state, eta):
    i, x, y, z = state
    p, r = stages[t]['states'][i], left[t % 8]
    low = norm(p, norm(r[:((t+3)//4) % 20], norm(r+r, 0)))
    h2 = (z+eta)//10
    h1 = (y+h2)//10
    h0 = (x+h1)//10
    low1, low2 = (x+low)//10, (y+(x+low)//10)//10
    odd = t % 2 == 1
    xp = (x+low)%10 + ((x+h1)%10 if odd else (p[-1]+h0)%10)
    yp = (y+low1)%10 + ((y+h2)%10 if odd else (x+h1)%10)
    zp = (z+low2)%10 + ((z+eta)%10 if odd else (y+h2)%10)
    assert all(0 <= q <= 1 for q in (low, h0, h1, h2))
    assert all(0 <= q <= 18 for q in (xp, yp, zp))
    assert (i, h0) in edges[t], ('saved positive missing edge', t, state, eta)
    return (edges[t][i, h0], xp, yp, zp)

decisions, terminal_counts = [], Counter()
for ordinal, d in enumerate(third['future_decisions']):
    item = {k: d[k] for k in ('preimage', 'future', 'parameter', 'old_index', 'c21', 'carries')}
    item['ordinal'] = ordinal
    if not d['feasible']:
        item.update(status='RETAINED_OLD_NEGATIVE', path=None, terminal53=None)
        decisions.append(item)
        continue
    e = d['witness']['endpoint']
    assert e['phase'] == 25
    state = (e['old_index'], e['first_extra'], e['second_extra'], e['third_extra'])
    path = []
    for t in range(25, 54):
        i, x, y, z = state
        v, live, choices = memo[t][i, x, y]
        bit = 1 << z
        assert v & bit and live & bit, ('saved witness must stay positive', ordinal, t, state)
        eta = 1 if choices & bit else 0
        path.append({'phase': t, 'state': list(state), 'eta': eta if t < 53 else None})
        if t < 53:
            state = chosen_step(t, state, eta)
    assert state in terminal, ('saved terminal missing from new219', state)
    survives = terminal[state]['feasible']
    item.update(status='CHOSEN_WITNESS_EXTENDS_TO65' if survives else 'CHOSEN_WITNESS_FAILS_PARENT_UNRESOLVED',
                path=path, terminal53=list(state), terminal65=[5,18,9,7] if survives else None,
                incoming_witness=d['witness'])
    decisions.append(item)
    terminal_counts[state] += 1

by_pair = {(d['preimage'], d['future']): d for d in decisions}
records = []
for record in third['records']:
    c = dict(record)
    chosen = [by_pair[record['preimage'], f] for f in record['retained_future']]
    assert chosen
    c['confirmed_chosen_future'] = [d['future'] for d in chosen if d['status'] == 'CHOSEN_WITNESS_EXTENDS_TO65']
    c['unresolved_future'] = [d['future'] for d in chosen if d['status'] == 'CHOSEN_WITNESS_FAILS_PARENT_UNRESOLVED']
    c['status'] = 'HAS_SAVED_CONTINUATION_TO65' if c['confirmed_chosen_future'] else 'ALTERNATIVES_UNRESOLVED'
    records.append(c)

confirmed_roots = sorted({tuple(d['parameter']) for d in decisions if d['status'] == 'CHOSEN_WITNESS_EXTENDS_TO65'})
original_roots = {tuple(p[k] for k in ('V', 'K', 'x', 'y')) for p in third['surviving_parameters']}
assert set(confirmed_roots) <= original_roots
summary = {
    'decisions': len(decisions),
    'decision_status_counts': dict(Counter(d['status'] for d in decisions)),
    'distinct_chosen_terminals': len(terminal_counts),
    'saved_records': len(records),
    'record_status_counts': dict(Counter(d['status'] for d in records)),
    'original_roots': len(original_roots),
    'roots_with_chosen_continuation65': len(confirmed_roots),
    'roots_requiring_alternative_search': len(original_roots-set(confirmed_roots)),
    'new_excluded_roots': 0,
    'new_feasibility_searches': 0,
    'old_query_replays': 0,
    'Lean_invocations': 0,
}
result = {
    'schema': 'p196-original-third-chosen-witness-terminal-projection-v1',
    'status': 'SAVED_WITNESS_PROJECTION_ONLY_NOT_LEAN_VERIFIED',
    'inputs': inputs,
    'program': pin(Path(__file__).read_bytes()),
    'summary': summary,
    'decisions': decisions,
    'records': records,
    'terminal_counts': [{'key': list(k), 'chosen_by': n, 'extends_to65': terminal[k]['feasible']} for k,n in sorted(terminal_counts.items())],
    'confirmed_chosen_roots': [list(p) for p in confirmed_roots],
    'unresolved_roots': [list(p) for p in sorted(original_roots-set(confirmed_roots))],
    'qualification': 'Followed only existing positive choice masks from25 through53. No alternative was evaluated or negative parent concluded. A chosen witness reaching a new negative terminal invalidates only that chosen path. A surviving path remains a truncated necessary continuation, never a full cap witness.'
}
OUT.mkdir(exist_ok=True)
with (OUT / 'RESULT_DATA.json').open('x') as f:
    json.dump(result, f, separators=(',', ':'))
    f.write('\n')
with (OUT / 'SUMMARY.json').open('x') as f:
    json.dump(summary, f, indent=2)
    f.write('\n')
print(json.dumps(summary, sort_keys=True))
