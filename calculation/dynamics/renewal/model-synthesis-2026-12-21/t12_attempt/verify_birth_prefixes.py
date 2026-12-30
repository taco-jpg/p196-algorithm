#!/usr/bin/env python3
"""Independently replay every saved root prefix through its 48-phase cycle.

For each phase the yet-unspecified interior supplies one of two high carry
bits. This verifies only the prefix's admissible interface, not an actual
complete decimal number, a centre, or an infinite nonpalindromic orbit.
"""
import json
from pathlib import Path

def step(row, inlet):
    low=[0]*(len(row)+1)
    high=[0]*(len(row)+1)
    high[-1]=inlet
    for i,p in enumerate(row):
        low[i+1]=(p+low[i])//10
    for i in range(len(row)-1,-1,-1):
        high[i]=(row[i]+high[i+1])//10
    g=high[0]
    ld=[(p+low[i])%10 for i,p in enumerate(row)]
    hd=[(p+high[i+1])%10 for i,p in enumerate(row)]
    return [ld[i]+(hd[i] if not g else (1 if i==0 else hd[i-1])) for i in range(len(row))],g

cases=json.loads(Path(__file__).with_name('birth_prefixes.json').read_text())
assert {c['id'] for c in cases}=={69,1961,3824,9669,12874,14772}
total=0
for case in cases:
    rows=case['rows']
    assert len(rows)==48
    assert all(len(row)==case['width'] for row in rows)
    assert all(0<=p<=18 for row in rows for p in row)
    ports=[]
    for t,row in enumerate(rows):
        assert row[0]==(10,1,2,5)[t%4]
        bits=[b for b in (0,1) if step(row,b)==(rows[(t+1)%48],int(t%4==0))]
        assert bits,(case['id'],t)
        ports.append(bits)
        total+=1
    print(json.dumps({'id':case['id'],'width':case['width'],'phases_checked':48,'status':'PASS'}))
print(f'PASS: {total} exact root-prefix phase transitions. No complete decimal witness claimed.')
