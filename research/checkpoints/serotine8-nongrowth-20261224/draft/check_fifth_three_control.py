#!/usr/bin/env python3
"""Check one hand-constructed ordinary history; no seed or width search."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
out = HERE/'fifth_three_control_4909006410.json'
if out.exists():
    raise SystemExit('Existing fixed-input evidence preserved; no repeated calculation.')
def reverse(n):
    return int(str(n)[::-1])
def paired(n):
    ds = list(map(int, str(n)[::-1]))
    return [a+b for a,b in zip(ds,reversed(ds))]
rows = [4909006410]
for _ in range(6):
    rows.append(rows[-1]+reverse(rows[-1]))
data = dict(schema='p196-fixed-fifth-three-two-incoming-control-v1',
    ordinary_orbit=rows, paired_profiles=[paired(n) for n in rows],
    widths=[len(str(n)) for n in rows], residues11=[n%11 for n in rows],
    residues9=[n%9 for n in rows],
    palindromes=[n==reverse(n) for n in rows],
    carry_clock=[int(len(str(b))>len(str(a))) for a,b in zip(rows,rows[1:])],
    status='COMPUTATIONAL_EVIDENCE_ONLY_LEAN_PENDING',
    whole_history_input_count=1, old_orbit_reevaluations=0,
    limitation='This fixed profile has digit sum divisible by3. It cannot satisfy the original196 persistent nonzero-mod3 condition, regardless of how its paired digits are realized.')
out.write_text(json.dumps(data,indent=2)+'\n')
print(json.dumps(data))
