#!/usr/bin/env python3
"""Finite complete mwNextJ continuation; no prescribed bulk or inlet.
Computational evidence only, not a Lean proof or all-time claim.
"""
import argparse
import json
from pathlib import Path
import full_correlated_trace as d
SCRIPT_ROOT=Path(__file__).resolve().parent

def runs(J):
    best={0:{'length':0},9:{'length':0},18:{'length':0}}
    i=0
    while i<len(J):
        j=i+1
        while j<len(J) and J[j]==J[i]:j+=1
        if J[i] in best and j-i>best[J[i]]['length']:
            best[J[i]]={'start':i,'length':j-i}
        i=j
    return best

def run(source,limit=300,outer=2):
    seed=source['rows'][-1]
    assert seed['t']==66 and seed['failure']=='ACTUAL_NEUTRAL_OPPOSITION'
    J=seed['left']+[9]*seed['neutral']+seed['right']
    a,k=outer,seed['inner']
    rows=[]
    first_left_failure=None
    first_formal_margin_failure=None
    for t in range(66,limit+1):
        row={'t':t,'junction':J,'outer':a,'inner':k,'runs':runs(J),
             'formalTemplateMargin':a>=2 and k>=2}
        rows.append(row)
        if not row['formalTemplateMargin'] and first_formal_margin_failure is None:
            first_formal_margin_failure=t
        raw=d.mw_next_j(t,J)
        U,V=d.U(t+1),d.V(t+1)
        pL=int(raw[:len(U)]==U)
        if pL==0 and first_left_failure is None:first_left_failure=t
        target=raw[len(U):] if pL else raw
        pR=0
        while len(target)>=len(V) and target[-len(V):]==V:
            target=target[:-len(V)]
            pR+=1
        # Natural-number counter updates are candidates outside the
        # sufficient >=2 theorem margin, checked by direct decimal equality.
        anext,knext=max(0,a+pL-1),max(0,k+pR+d.pc(t)-2)
        source_digits=d.digits(d.mwtm(t,J,a,k))
        next_digits=d.digits(d.add(source_digits,source_digits[::-1]))
        expected_digits=d.digits(d.mwtm(t+1,target,anext,knext))
        row.update({'rawJunction':raw,'leftTrim':pL,'rightTrim':pR,
                    'actualLeftPrefix':raw[:len(U)],'requiredLeftTile':U,
                    'nextOuter':anext,'nextInner':knext,'nextRuns':runs(target),
                    'fullRecut':raw==U*pL+target+V*pR,
                    'nonpal':source_digits!=source_digits[::-1],
                    'ordinaryStep':next_digits==expected_digits})
        if not(row['fullRecut'] and row['nonpal'] and row['ordinaryStep']):
            row['failure']='FULL_ORDINARY_CHECK'
            break
        J,a,k=target,anext,knext
    return {'label':source['label'],'initialOuter':outer,
            'status':rows[-1].get('failure','FINITE_LIMIT'),
            'firstLeftPrefixFailure':first_left_failure,
            'firstFormalMarginFailure':first_formal_margin_failure,'rows':rows}

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--input',default=str(SCRIPT_ROOT/'unpaired_channel_trace.json'))
    parser.add_argument('--out',default=str(SCRIPT_ROOT/'literal_template_trace.json'))
    parser.add_argument('--limit',type=int,default=300)
    parser.add_argument('--outer',type=int,default=2)
    args=parser.parse_args()
    initial=json.loads(Path(args.input).read_text())
    results=[run(source,args.limit,args.outer) for source in initial['results']]
    payload={'status':'COMPUTATIONAL_EVIDENCE_ONLY','sourcePin':d.SOURCE_PIN,
             'scope':'Full original junction continuation; no imposed neutral or absorbing bulk',
             'leftPolicy':'Peel one actual U tile if present; otherwise zero. Not a search over all outer gauges.',
             'rightPolicy':'Maximal exact complete V tile suffix','results':results}
    Path(args.out).write_text(json.dumps(payload,indent=2)+'\n')
    for result in results:
        row=result['rows'][-1]
        print(json.dumps({'label':result['label'],'status':result['status'],
                          'firstLeftPrefixFailure':result['firstLeftPrefixFailure'],
                          'lastTime':row['t'],'outer':row['outer'],'inner':row['inner'],'runs':row['runs']}))
