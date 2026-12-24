"""phases.txt = per-phase data of the N76 fixture (t = 0..76) for the C++ programs, derived from mw.py.

    python3 export_phases.py           # (re)write phases.txt
    python3 export_phases.py --check   # fail unless phases.txt equals what mw.py produces

Format: first line 77; then for each phase `t pB pJL pJR pC` followed by six lines `len v1 .. vlen`
for B, U, left, right, V, C (least significant coefficient first).
"""
import os, sys
from mw import pieces, trims

lines = ['77']
for t in range(77):
    p, r = pieces(t), trims(t)
    lines.append('%d %d %d %d %d' % (t, r['pB'], r['pJL'], r['pJR'], r['pC']))
    for key in ('B', 'U', 'left', 'right', 'V', 'C'):
        lines.append('%d %s' % (len(p[key]), ' '.join(map(str, p[key]))))
text = '\n'.join(lines) + '\n'
out = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'phases.txt')
if '--check' in sys.argv:
    assert open(out).read() == text, 'phases.txt differs from mw.py'
    print('phases.txt matches mw.py')
else:
    open(out, 'w').write(text)
