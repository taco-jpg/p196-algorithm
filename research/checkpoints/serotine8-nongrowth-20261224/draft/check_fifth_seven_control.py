#!/usr/bin/env python3
"""One hand-constructed candidate at the surviving fifth-coordinate minimum."""
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
OUT=HERE/'fifth_seven_control_2527910000.json'
if OUT.exists():raise SystemExit('Original fixed-input evidence exists; do not repeat.')
def reverse(n):return int(str(n)[::-1])
def profile(n):
    ds=list(map(int,str(n)[::-1]))
    return [a+b for a,b in zip(ds,reversed(ds))]
rows=[2527910000]
for _ in range(7):rows.append(rows[-1]+reverse(rows[-1]))
d=dict(schema='p196-single-fifth-seven-control-v1',input=rows[0],
    ordinary_orbit=rows,paired_profiles=[profile(n) for n in rows],
    widths=[len(str(n)) for n in rows],
    residues11=[n%11 for n in rows],residues9=[n%9 for n in rows],
    palindromes=[n==reverse(n) for n in rows],
    carry_clock=[int(len(str(b))>len(str(a))) for a,b in zip(rows,rows[1:])],
    target_time=3,target_fifth=profile(rows[3])[4],
    input_evaluations=1,old_control_reevaluations=0,seed_or_width_searches=0,
    lean_processes=0,status='COMPUTATIONAL_EVIDENCE_ONLY_LEAN_CERTIFICATE_PENDING',
    qualification='No orbit196 membership or general surviving-row realization follows from this single ordinary history.')
OUT.write_text(json.dumps(d,indent=2)+'\n')
print(json.dumps(d))
