"""Base-6 control (T. B. Hughes 2026, https://mathdiscoveries.org/results/lychrel-base-6-families).
x(m) = 133535 5^m M 0^m 003443, y(m) = 13343 0^m M' 5^m 52443 (M' = 5 - M digitwise).
1. Big-integer check: T^12 x(m) = x(m+3), T^12 y(m) = y(m+3), no palindrome in between, m = 0..11.
2. Repository mirror (calculation/bands/neutral/neutral_band_search.py): template_of + run give a 12-edge cycle with cycleOK(6) True;
   prints the streams and trim pattern that cauto_fast needs.
3. --lean: writes lean/P196/Nondecimal/Base6/NeutralCycle/Base6.lean (the committed file is this output)."""
import os, sys
from pathlib import Path
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'bands', 'neutral'))
import neutral_band_search as N
b = 6
M = "51205333311140120314023333455033454445045111143030303402105410435042415533433154131110322133335011"
Mp = ''.join(str(5 - int(c)) for c in M)
x = lambda m: "133535" + "5" * m + M + "0" * m + "003443"
y = lambda m: "13343" + "0" * m + Mp + "5" * m + "52443"
def rev(n):
    d = N.digits(b, n); return sum(v * b ** k for k, v in enumerate(d[::-1]))
def s6(n): return ''.join(map(str, reversed(N.digits(b, n))))
def pal(n): d = N.digits(b, n); return d == d[::-1]
ok = True
for f in (x, y):
    for m in range(12):
        n = int(f(m), 6)
        for t in range(12):
            n = n + rev(n); ok &= not pal(n)
        ok &= s6(n) == f(m + 3)
print('1. T^12 f(m) = f(m+3), no palindromes, m = 0..11, both families:', ok)
for name, f in (('x', x), ('y', y)):
    B, C, g = N.template_of(b, int(f(20), 6))
    es = N.run(b, B, C, 200, 400)[1]
    print(f'2. {name}: |B| {len(B)} |C| {len(C)} edges {len(es)} cycleOK {N.cycleOK(b, es, es[0][0], es[0][1])}',
          'e1', ''.join(str(N.e1(b, e[0])) for e in es), 'gam', ''.join(str(N.gam(b, e[0], e[1])) for e in es),
          'v', ''.join(str(e[5]) for e in es), 'm0', len(es[0][1]))
if '--lean' in sys.argv:
    B, C, g = N.template_of(b, int(x(20), 6))
    es = N.run(b, B, C, 200, 400)[1]
    names, defs = {}, []
    def nm(kind, lst):
        key = (kind, tuple(lst))
        if key not in names:
            names[key] = f'{kind}{sum(1 for k in names if k[0] == kind)}'
            defs.append(f'def {names[key]} : List Nat := [{", ".join(map(str, lst))}]')
        return names[key]
    edges = [f'⟨{nm("ext", e[0])}, {nm("ctr", e[1])}, {nm("ext", e[2])}, {nm("ctr", e[3])}, {e[4]}, {e[5]}⟩' for e in es]
    sg = sum(N.gam(b, e[0], e[1]) for e in es); sn = sum(e[4] + e[5] for e in es)
    B0, C0 = names[('ext', tuple(es[0][0]))], names[('ctr', tuple(es[0][1]))]
    src = open(os.path.join(HERE, 'Base6.lean.in')).read()
    # The retained template keeps its historical bytes; translate only its emitted import.
    src = src.replace('import P196.Drafts.Agent120NeutralBandCalibration.A120Certificate\n',
                      'import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Certificate\n', 1)
    src = src.replace('@DEFS@', '\n'.join(defs)).replace('@EDGES@', ',\n   '.join(edges))
    src = src.replace('@B0@', B0).replace('@C0@', C0).replace('@SG@', str(sg)).replace('@SN@', str(sn)).replace('@G@', str(2 + sg))
    out = str((next(p for p in Path(__file__).resolve().parents if (p / "AGENTS.md").is_file() and (p / "lean").is_dir())) / 'lean' / 'P196' / 'Nondecimal' / 'Base6' / 'NeutralCycle' / 'Base6.lean')
    open(out, 'w').write(src); print('wrote', os.path.normpath(out))
