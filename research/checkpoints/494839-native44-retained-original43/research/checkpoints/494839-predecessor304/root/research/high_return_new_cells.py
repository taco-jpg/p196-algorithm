from pathlib import Path
import ast, itertools, json, hashlib

ROOT = Path(__file__).resolve().parent
WORK = ROOT.parents[2]
SPEC = WORK / 'runtime_pending/terminal53_copy_restore/sources/P196/W20ScalarT240/Spec.lean'
spec = SPEC.read_text()
left_rows = ast.literal_eval(spec.split('def leftRows : List (List Nat) := ', 1)[1].split('\n\ndef leftRow', 1)[0])

def norm(q, carry):
    out = []
    for x in q:
        out.append((x + carry) % 10)
        carry = (x + carry) // 10
    return out, carry

def low_port(t, j):
    row = left_rows[t % 8]
    return norm(row[:j % 20], norm(row + row, 0)[1])[1]

def high_port(t, j):
    row = left_rows[t % 8]
    return norm(row[j % 20:][::-1], norm(row[::-1] + row[::-1], 0)[1])[1]

def step(t, q, inward):
    cut = (t + 3) // 4
    low = norm(q, low_port(t, cut))[0]
    high = norm(q[::-1], inward)[0][::-1]
    left = (left_rows[t % 8][(cut + 19) % 20] + high_port(t, cut + 20)) % 10
    raw = [low[i] + (high[i] if t % 2 else left if i == 0 else high[i - 1]) for i in range(len(q))]
    return raw[1:] if t % 4 == 0 else raw

target = ROOT / 'HIGH_RETURN_NEW_CELLS.json'
assert not target.exists(), 'New-cell exploration is already saved; read the existing result.'
retained = []
for w, old_cut in [(13, 0), (17, 1)]:
    for x, a, b, c, d in itertools.product(range(19), range(2), range(2), range(2), range(2)):
        if (x + a) // 10 != old_cut:
            continue
        q58 = step(57, [8, 9, 5, w, x], a)[:5]
        q59 = step(58, q58, b)[:5]
        q60 = step(59, q59, c)[:5]
        q61 = step(60, q60, d)[:4]
        cut59four = (q59[4] + c) // 10
        cut59three = (q59[3] + cut59four) // 10
        if cut59three != 0 or q61[:2] != [7, 8]:
            continue
        allowed = {11: [10, 11, 14, 15], 12: [10, 11, 14, 15, 16]}
        if q61[2] not in allowed or q61[3] not in allowed[q61[2]]:
            continue
        retained.append(dict(w=w, x=x, a=a, b=b, c=c, d=d, q58=q58, q59=q59, q60=q60, q61=q61))
data = {'status': 'COMPUTATIONAL_ONLY_PENDING_LEAN', 'new_domain_cells': 608,
        'sources': [[13, 0], [17, 1]], 'spec_sha256': hashlib.sha256(SPEC.read_bytes()).hexdigest(),
        'retained': retained}
target.write_text(json.dumps(data, indent=2) + '\n')
for w in [13, 17]:
    rows = [r for r in retained if r['w'] == w]
    print(json.dumps({'w': w, 'count': len(rows), 'xa': sorted({(r['x'], r['a']) for r in rows}),
                      'xbc': sorted({(r['x'], r['a'], r['b'], r['c'], r['q61'][2], r['q61'][3]) for r in rows})}))
