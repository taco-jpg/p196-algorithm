#!/usr/bin/env python3
"""Read-only unit-consequence audit of the retained T72 formula.

No Inst.build call, no formula generation, no solver/search, no process control.
The constructor supplies existing row geometry. Clauses come only from the
hash-pinned original ZIP member. A single forward scan performs unit consequences.
This is computational evidence, not a Lean encoding-equivalence theorem.
"""
from pathlib import Path
import hashlib, importlib.util, json, os, resource, time, zipfile
ROOT=Path(__file__).resolve().parent
resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
source=ROOT/'audit_sources/calculation/decimal_frontier/round12/k1_sat/tsat.py'
assert hashlib.sha256(source.read_bytes()).hexdigest()=='269a9abfd125b6f12ed32ca4d99ccafcc60ac6e3ab1c562107861c9df892e312'
spec=importlib.util.spec_from_file_location('retained_tsat_geometry',source)
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
lat=mod.load_lattice('rec0')
J=[('v',f'J{i}') for i in range(24)]
def core(r):
    h=J+[10,10,4]*r
    return h+[10,10]+h[::-1]
inst=mod.Inst(lat,8,72,0,core(32),core(38),margin=2)
lo0=min(inst.a[1]-1,inst.a[0])
coordinates=[(0,i) for i in range(lo0,inst.M[0])]
present=set(range(lo0,inst.M[0]))
for t in range(72):
    bt=inst.a[t+1]-1
    for i in range(bt,inst.a[t]):
        if i not in present: coordinates.append((t,i))
    coordinates.extend((t+1,i) for i in range(inst.a[t+1],inst.M[t+1]))
    present=set(range(inst.a[t+1],inst.M[t+1]))
# Evaluate the already Lean-verified coreStep recurrence, not the free orbit.
R=[10,10,4]*32+[10,10]+[4,10,10]*32
cores=[R]
for t in range(72):
    d=[];carry=0
    for v in R:
        d.append((v+carry)%10);carry=(v+carry)//10
    d=d[1:]
    if lat.g[t%len(lat.g)]==0: d=d[:-1]
    R=[a+b for a,b in zip(d,reversed(d))]
    cores.append(R)
starts={};values=bytearray(474920);unit_count=0;clauses=0;group=0;conflicts=[]
t0=time.monotonic()
member='constructive/t72_v3/t72_rec0_q8_v3_r32_j24.cnf'
with zipfile.ZipFile(ROOT/'P196_T72_RetainedSearch_2026-12-22.zip') as z:
    with z.open(member) as stream:
        for raw in stream:
            if raw[:1] in (b'p',b'c') or not raw.strip(): continue
            lits=list(map(int,raw.split()))
            assert lits[-1]==0
            lits.pop();clauses+=1
            if len(lits)==19 and all(x>0 for x in lits):
                assert lits==list(range(lits[0],lits[0]+19))
                assert group<len(coordinates)
                starts[coordinates[group]]=lits[0];group+=1
            unknown=0;unit=0;satisfied=False
            for lit in lits:
                val=values[abs(lit)]
                if val==0:
                    unknown+=1;unit=lit
                elif (val==1)==(lit>0):
                    satisfied=True;break
            if not satisfied:
                if unknown==1:
                    values[abs(unit)]=1 if unit>0 else 2
                    unit_count+=1
                elif unknown==0:
                    conflicts.append(clauses)
assert group==len(coordinates)
assert clauses==5543352
rows=[];missing=[]
for t in range(73):
    first=223+t
    assert len(cores[t])==194-2*t+(t+1)//2
    fixed=0;total=0
    for i in range(first,inst.M[t]):
        val=cores[t][i-first]
        lit=starts[(t,i)]+val
        total+=1
        if values[lit]==1: fixed+=1
        else: missing.append({'t':t,'i':i,'expected':val,'literal':lit,'state':values[lit]})
    rows.append({'t':t,'expected':total,'derived':fixed})
receipt={'classification':'COMPUTATIONAL_READ_ONLY_ENCODING_AUDIT',
    'original_cnf_sha256':'fe4f36b56bb0c6053ad1c309fe56f03e0de532e1b0f0532546377f8df57521f4',
    'scan':'one forward unit-consequence scan, without rescanning or search',
    'clauses':clauses,'coefficient_groups':group,'assigned_literals':unit_count,
    'conflicting_clause_indices':conflicts,'central_expected':sum(r['expected'] for r in rows),
    'central_derived':sum(r['derived'] for r in rows),'central_missing':missing,
    'rows':rows,'seconds':time.monotonic()-t0,
    'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'existing_Lean_basis':'V3FiniteReturnBridge.central_protected and core_step_checked',
    'limit':'The Python parser/allocation correspondence is not formally verified. This does not claim an all-time result, a new CNF verdict, or current process liveness.'}
(ROOT/'CORE_FORWARD_UNITS_AUDIT.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:v for k,v in receipt.items() if k not in ('rows','central_missing')},indent=2))
print('missing_first_10',missing[:10])
