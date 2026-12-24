#!/usr/bin/env python3
"""Exact fixed-C pairword probe; finite computational evidence only.
Three accepted B heads, each19 choices at index5 and10 even centers.
No Lean/checker invocation, generic inverse procedure, or seed search.
"""
from itertools import product
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
C = [3,10,16,18,16,10,12,12,10,16,18,16,10,3]
B_HEADS = [[12,7,9,9,7], [12,16,18,18,16], [12,16,18,18,7]]
A_HEADS = [[6,3,9,9,13], [6,3,9,14,13], [6,3,14,14,3],
           [6,8,9,9,8], [6,8,9,9,3]]
C_CLOCK = [0,0,1,0,1,0,0,0]

def words(head):
    for x,y in product(range(19),range(0,19,2)):
        half = head+[x]
        yield half+[y]+half[::-1]

def step(q):
    assert q == q[::-1] and all(0<=x<=18 for x in q)
    assert len(q)%2 == 0 or q[len(q)//2]%2 == 0
    ds,cs,c = [],[0],0
    for x in q:
        ds.append((x+c)%10)
        c = (x+c)//10
        cs.append(c)
    assert c in (0,1)
    if c: ds.append(c)
    assert ds[-1]>0
    return [x+y for x,y in zip(ds,ds[::-1])],ds,cs

def value(ds):
    return sum(x*10**i for i,x in enumerate(ds))

def realize(q):
    ds=[0]*len(q)
    for i in range(len(q)//2):
        ds[i]=max(0,q[i]-9)
        ds[len(q)-1-i]=q[i]-ds[i]
    ds[len(q)//2]=q[len(q)//2]//2
    assert ds[-1]>0 and all(0<=x<=9 for x in ds)
    assert [x+y for x,y in zip(ds,ds[::-1])]==q
    return value(ds)

def literal_ten(a,b):
    n=realize(a); rows=[]
    for t in range(11):
        ds=list(map(int,reversed(str(n))))
        q=[x+y for x,y in zip(ds,ds[::-1])]
        nq,nds,cs=step(q)
        if t==0: assert q==a and cs[-1]==0
        if t==1: assert q==b and cs[-1]==1
        if t==2: assert q==C
        if 2<=t<10: assert cs[-1]==C_CLOCK[t-2]
        rows.append({'time':t,'value':str(n),'width':len(ds),
            'digits_lsf':ds,'pairword':q,'carries':cs,
            'mod11':n%11,'mod3':n%3,'palindrome':ds==ds[::-1]})
        if t<10:
            nxt=n+int(str(n)[::-1])
            assert nxt==value(nds)
            n=nxt
    hits=[r['time'] for r in rows if r['palindrome']]
    assert hits and min(hits)==10
    assert all(r['mod3']!=0 for r in rows)
    return {'seed':rows[0]['value'],'first_palindrome_time':10,
        'all_rows_zero_mod11':all(r['mod11']==0 for r in rows),
        'all_rows_nonzero_mod3':True,'rows':rows}

def main():
    candidates=[]; matches=[]
    for head in B_HEADS:
        for b in words(head):
            out,ds,cs=step(b)
            match=cs[-1]==1 and out==C
            candidates.append({'B_head':head,'free':[b[5],b[6]],
                'output':out,'growth':cs[-1], 'exact_match':match})
            if match:
                matches.append({'B_word':b,'C_digits_lsf':ds,'B_carries':cs})
    assert len(candidates)==570
    for rec in matches:
        rec['C_value']=str(value(rec['C_digits_lsf']))
        rec['C_mod11']=value(rec['C_digits_lsf'])%11
    targets={tuple(r['B_word']):r for r in matches}
    a_candidates=[]; a_matches=[]; controls=[]
    for head in A_HEADS:
        for a in words(head):
            out,ds,cs=step(a)
            match=cs[-1]==0 and tuple(out) in targets
            a_candidates.append({'A_head':head,'free':[a[5],a[6]],
                'output':out,'growth':cs[-1], 'exact_B_match':match})
            if match:
                a_matches.append({'A_word':a,'B_word':out,
                    'A_carries':cs,'B_digits_lsf':ds})
                controls.append(literal_ten(a,out))
    assert len(a_candidates)==950
    result={'verification_status':'PYTHON_CHECKED_NOT_LEAN_ACCEPTED',
        'C_word':C,'B_heads':B_HEADS,'B_candidates':len(candidates),
        'B_matches':matches,
        'A_heads':A_HEADS,'A_candidates':len(a_candidates),
        'A_matches':a_matches,'ten_step_controls':controls,
        'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'scope':'All three B heads permitted by accepted SparseSeventeenAncestry when C3=18 and C4=16; width13 fixed.'}
    (ROOT/'B_candidates.json').write_text(json.dumps(candidates,indent=2)+'\n')
    (ROOT/'A_candidates.json').write_text(json.dumps(a_candidates,indent=2)+'\n')
    (ROOT/'probe_result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'B_candidates':len(candidates),'B_matches':len(matches),
        'B_emissions':[(r['B_word'][:7],r['C_value'],r['C_mod11']) for r in matches],
        'A_candidates':len(a_candidates),'A_matches':len(a_matches),
        'controls':[{k:r[k] for k in ['seed','first_palindrome_time','all_rows_zero_mod11','all_rows_nonzero_mod3']} for r in controls]},indent=2))

if __name__=='__main__': main()
