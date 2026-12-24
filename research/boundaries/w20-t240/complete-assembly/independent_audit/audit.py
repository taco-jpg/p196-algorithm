from pathlib import Path
from collections import Counter
import hashlib
import json

ROOT = Path('/dev/shm/p196_494839_assembly_control')
OUT = Path(__file__).parent
fixture = json.loads((ROOT / 'fixture.json').read_text())
source = json.loads((OUT / 'frozen-source-values.json').read_text())
samples = json.loads((ROOT / 'samples.json').read_text())
reported = json.loads((ROOT / 'receipt.json').read_text())

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

assert fixture['source_commit'] == source['source_commit']
assert fixture['heads'] == source['heads']
assert fixture['bands'] == source['bands'] == source['spec_bands']
assert fixture['scalar'] == source['spec_scalar']
assert fixture['stock'] == [2, 1, 1, 2]
for name, digest in reported['files'].items():
    assert sha(ROOT / name) == digest, name

def norm(word, carry):
    digits = []
    for coefficient in word:
        carry, digit = divmod(coefficient + carry, 10)
        digits.append(digit)
    return digits, carry

def pair(word):
    return [a + b for a, b in zip(word, word[::-1])]

def row(t): return source['bands'][t % 8]
def cap(t): return source['heads'][t % 8]
def scalar(t): return source['spec_scalar'][t % 6]
def carry(t): return int(10 <= scalar(t))
def digit(t): return (scalar(t) + carry(t)) % 10
def stock(t): return [2, 1, 1, 2][t % 4]
def cut(t): return (t + 3) // 4
def clock(t): return int(t % 2 == 0)
def advance(t): return int(t % 4 == 0)

def low(t, j):
    r = row(t)
    return norm(r[:j % 20], norm(r + r, 0)[1])[1]

def high(t, j):
    r = row(t)
    return norm(r[j % 20:][::-1], norm(r[::-1] + r[::-1], 0)[1])[1]

def high_digit(t, j):
    return (row(t)[j % 20] + high(t, j + 1)) % 10

def small(t, q):
    a = row(t)[:cut(t) % 20]
    return a + q + [scalar(t)] * stock(t) + q[::-1] + a[::-1]

def template(t, count, c):
    return cap(t) + row(t) * count + c + row(t)[::-1] * count + cap(t)[::-1]

def actual_core(t, c):
    inlet = norm(cap(t), 0)[1]
    center, outgoing = norm(c, inlet)
    high_tile = norm(row(t)[::-1], outgoing)[0]
    hcap, overflow = norm(cap(t)[::-1], norm(row(t)[::-1], 0)[1])
    marker = [] if overflow == 0 else [hcap[0]]
    return pair(norm(row(t), inlet)[0] + center + high_tile + marker)

def ordinary_word_step(coefficients):
    # Independent of the original JS Horner and decimal-string operations.
    number = sum(a * 10 ** i for i, a in enumerate(coefficients))
    assert number > 0
    ds = []
    while number:
        number, remainder = divmod(number, 10)
        ds.append(remainder)
    return pair(ds)

def physical_edge(t, src, dst):
    width = len(src)
    assert 0 < width and len(dst) == width
    assert all(0 <= a <= 18 for a in src + dst)
    u, low_exit = norm(src, low(t, cut(t)))
    v_reversed, high_exit = norm(src[::-1], carry(t))
    assert low_exit == carry(t)
    assert high_exit == high(t, cut(t))
    v = v_reversed[::-1]
    raw = [u[i] + (v[i] if clock(t) == 0 else
                  high_digit(t, cut(t) + 19) if i == 0 else v[i-1])
           for i in range(width)]
    raw += [digit(t) + (digit(t) if clock(t) == 0 else v[width-1])]
    nt = (t + 1) % 240
    if advance(t):
        assert raw[0] == row(nt)[cut(t) % 20]
        assert raw[1:] == dst
    else:
        assert raw[:width] == dst
        assert raw[width] == scalar(nt)

finite_rows = []
for t in range(240):
    j = cut(t) % 20
    r = row(t)
    hc = norm(r[::-1] + r[::-1], 0)[1]
    js_p = (r[(j + 19) % 20] +
            norm(r[((j + 19) + 1) % 20:][::-1], hc)[1]) % 10
    assert js_p == high_digit(t, cut(t) + 19)
    assert stock((t + 1) % 240) == stock(t) + clock(t) - 2 * advance(t)
    assert norm([scalar(t)] * stock(t), carry(t)) == ([digit(t)] * stock(t), carry(t))
    assert scalar((t + 1) % 240) == 2 * digit(t)
    p = cap(t) + r + r[:j]
    p_low, p_low_carry = norm(p, 0)
    p_high, overflow = norm(p[::-1], high(t, cut(t)))
    assert p_low_carry == low(t, cut(t))
    assert overflow == clock(t)
    assert p_high[0] == js_p
    if overflow == 0:
        assert p_high[-1] != 0
        aligned = p_high
    else:
        aligned = p_high[1:] + [1]
    exterior = [a + b for a, b in zip(p_low, aligned[::-1])]
    nt = (t + 1) % 240
    gain = cut(t + 1) // 20 - cut(t) // 20
    assert gain == int(j + advance(t) >= 20)
    if advance(t):
        exterior += [row(nt)[j]]
    expected_exterior = cap(nt) + row(nt) * (1 + gain) + row(nt)[:cut(nt) % 20]
    assert exterior == expected_exterior
    finite_rows.append({'t': t, 'cut_mod20': j, 'preceding_high_digit': js_p,
                        'overflow': overflow, 'tile_gain': gain})

coverage = Counter()
for sample in samples:
    t, width = sample['t'], sample['width']
    src, dst = sample['source'], sample['target']
    assert 0 <= t < 240 and width in (4, 23)
    assert len(src) == width
    physical_edge(t, src, dst)
    c = small(t, src)
    nt = (t + 1) % 240
    gain = cut(t + 1) // 20 - cut(t) // 20
    assert sample['wrap'] == gain
    assert sample['stock'] == stock(t)
    assert sample['nextStock'] == stock(nt)
    expected_core = row(nt) * (1 + gain) + small(nt, dst) + row(nt)[::-1] * (1 + gain)
    assert actual_core(t, c) == expected_core
    assert ordinary_word_step(template(t, 1, c)) == template(nt, 1 + gain, small(nt, dst))
    coverage[(width, t)] += 1

assert len(samples) == reported['samples'] == 1920
assert set(coverage) == {(width, t) for width in (4, 23) for t in range(240)}
assert all(n == 4 for n in coverage.values())
assert sum(row['tile_gain'] for row in finite_rows) == 3
result = {
    'status': 'PASS',
    'kind': 'independent-computational-and-source-audit-only',
    'source_commit': source['source_commit'],
    'source_blobs': source['source_blobs'],
    'sample_count': len(samples), 'widths': [4, 23], 'phase_count': 240,
    'original_edges_recomputed': True,
    'original_nextCore_recomputed': True,
    'ordinary_decimal_wordStep_recomputed': True,
    'exterior_port_and_pairing_rows_recomputed': 240,
    'tile_gain_phases': [r['t'] for r in finite_rows if r['tile_gain']],
    'boundary_rows': [r for r in finite_rows if r['t'] in (0, 76, 79, 80, 156, 159, 160, 236, 239)],
    'no_new_samples': True, 'no_Lean_verification_claim': True,
    'files': {str(p): sha(p) for p in [ROOT/'assembly-control.cjs', ROOT/'fixture.json',
                                     ROOT/'samples.json', OUT/'frozen-source-values.json', Path(__file__)]},
}
(OUT / 'audit-receipt.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
