#!/usr/bin/env python3
"""Bounded local carry equations only: no orbit, certificate or transition-query API."""
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parent

def ng(head):
    states=[([],[],[],0,0)]
    for y in head:
        out=[]
        for xs,ls,hs,lo,hi in states:
            for x in range(19):
                for b in range(2):
                    a=(x+lo)//10
                    if a<=1 and (x+b)//10==hi and (x+lo)%10+(x+b)%10==y:
                        out.append((xs+[x],ls+[a],hs+[b],a,b))
        states=out
    return [dict(source=x,low=l,far=h) for x,l,h,_,_ in states]

def growing(head):
    states=[]
    for x in range(1,19):
        for a in range(2):
            if (x+a)//10==1 and 1+x%10==head[0]:
                states.append(([x],[x//10],[a],x//10,a))
    for y in head[1:]:
        out=[]
        for xs,ls,hs,lo,hi in states:
            prev=xs[-1]
            for x in range(19):
                for b in range(2):
                    a=(x+lo)//10
                    if a<=1 and (x+b)//10==hi and (x+lo)%10+(prev+hi)%10==y:
                        out.append((xs+[x],ls+[a],hs+[b],a,b))
        states=out
    return [dict(source=x,low=l,far=h) for x,l,h,_,_ in states]

def main():
    heads=[[10,6,0,3],[10,6,0,12],[5,3,0,1],[5,3,0,6],
           [2,11,9,10],[2,11,9,12],[1,5,9,15],[1,5,9,16],
           [1,5,14,14],[1,5,14,15]]
    results=[{'current':h,'NG':ng(h),'G':growing(h)} for h in heads]
    expected={
      (10,6,0,3):[[5,3,0,1]],(10,6,0,12):[[5,3,0,6]],
      (5,3,0,1):[[2,11,9,10]],(5,3,0,6):[[2,11,9,12]]}
    checks=[]
    for row in results:
        h=tuple(row['current'])
        if h in expected:
            checks.append({'head':h,'check':'expected NG sources','pass':[x['source'] for x in row['NG']]==expected[h]})
            checks.append({'head':h,'check':'growing impossible locally','pass':row['G']==[]})
    checks.append({'head':[1,5,9,16],'check':'growing fourth exceeds accepted bound15','pass':growing([1,5,9,16])==[]})
    checks.append({'head':[1,5,14,14],'check':'existing large fourth exclusion local consistency','pass':growing([1,5,14,14])==[]})
    checks.append({'head':[1,5,14,15],'check':'existing large fourth exclusion local consistency','pass':growing([1,5,14,15])==[]})
    assert all(x['pass'] for x in checks)
    out={'schema':'P196.1060.LocalScalarEvidence.v1','status':'DIAGNOSTIC_ONLY_NOT_A_PROOF_OR_ACTUAL_OCCURRENCE',
         'equations':{'NG':'a=(x+lo)//10; hi=(x+b)//10; y=(x+lo)%10+(x+b)%10',
                      'G':'a=(x+lo)//10; hi=(x+b)//10; y=(x+lo)%10+(prev+hi)%10',
                      'G_outer':'1+x%10=y0; (x+a)//10=1; low1=x//10'},
         'domains':'x in0..18, all carry bits in0..1; G first source positive. NG first-source zero is retained as raw scalar data and does not satisfy actual Admissible.',
         'retention':'All local branches and final low/far ports are saved. No canonical reflection or actual orbit occurrence is inferred.',
         'results':results,'checks':checks,'check_count':len(checks),'failed':0,
         'orbit_evaluations':0,'original_transition_query_api_calls':0,
         'FwdW3_recomputations':0,'Lean_or_checker_calls':0}
    (ROOT/'scalar_evidence.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'checks':len(checks),'results':results}))

if __name__=='__main__':main()
