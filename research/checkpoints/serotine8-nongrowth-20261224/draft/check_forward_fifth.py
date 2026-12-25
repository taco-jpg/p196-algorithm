#!/usr/bin/env python3
"""One bounded 19-by-8 table of the accepted forwardPrefix definition.

There is no seed/width search or newly defined physical transition model.
Each physical use must separately bind these bits through actual_forwardPrefix.
"""
import hashlib
import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE/'forward_fifth_152_rows.json'
if OUT.exists():
    raise SystemExit('Original 152-row evidence already exists; no reevaluation.')
SOURCE = HERE.parent/'standalone_oddblock_staging/preflight/accepted_imports/actualprefix/lean/P196/Agent104P620Witness/ActualPrefix.lean'
source_raw = SOURCE.read_bytes()
assert hashlib.sha256(source_raw).hexdigest() == '12ab93f4075277e7ea53eb989d44d28450755d4533a6a071bed87926ca552df5'

def existing_forward_prefix(s, e):
    x = 0
    low = []
    for a in s:
        low.append((a+x) % 10)
        x = (a+x) // 10
    high = []
    y = e
    for a in reversed(s):
        high.append((a+y) % 10)
        y = (a+y) // 10
    high.reverse()
    if y != 0:
        high.insert(0,1)
    return [a+b for a,b in zip(low,high)], y

rows = []
for a in range(19):
    for bits in itertools.product(range(2),repeat=3):
        profiles = [[18,1,1,1,a]]
        outer = []
        for e in bits:
            next_profile, out = existing_forward_prefix(profiles[-1],e)
            profiles.append(next_profile)
            outer.append(out)
        rows.append(dict(a=a,bits=list(bits),profiles=profiles,
            terminal_carries=outer,fifth=profiles[-1][4],
            final_prefix_low=all(v<=9 for v in profiles[-1])))
allowed = sorted({r['a'] for r in rows if r['final_prefix_low']})
result = dict(schema='p196-original1110-exact-forward-fifth-152-rows-v1',
    accepted_source_sha256=hashlib.sha256(source_raw).hexdigest(),
    finite_parameter_rows=152, rows=rows,
    allowed_fifth_from_final_low_prefix=allowed,
    excluded_fifth=sorted(set(range(19))-set(allowed)),
    all_three_abstract_terminal_carries_are_one=all(r['terminal_carries']==[1,1,1] for r in rows),
    after_pending_two_actual_incoming_bound=[a for a in allowed if a>=3],
    status='COMPUTATIONAL_EVIDENCE_ONLY_SCALAR_AND_PHYSICAL_LEAN_ADAPTER_PENDING',
    old_table_reevaluations=0, seed_or_width_searches=0, native_lean_processes=0,
    qualification='Only a necessary finite support. No full-word realization or reachability is inferred; every physical application must use its three actual computed inner carries and the accepted nongrowing-palindrome implication.')
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='rows'}))
