#!/usr/bin/env python3
"""Supplied rec0 contact classification; no new census.
COMPUTATIONAL EVIDENCE ONLY; see ContactStates.lean for finite proof.
"""
import argparse,json
from pathlib import Path
import full_correlated_trace as d
from audit_recovered_capture import read_json,fixed_four,first_boundary

def classify(receipt):
    rows=[d.U(t) for t in range(8)]
    clock=[d.growth(t) for t in range(8)]
    states={tuple(e['state']):e['potential'] for e in receipt['originalClosedStates']}
    edges=[]
    for s,p in states.items():
        start=(s[1]+18)%20
        if start>1:
            continue
        for port in (0,1):
            z,delta=fixed_four(rows,clock,s,port)
            position=41+start+delta
            if position>=41:
                continue
            pn=states[z]
            assert z==(4,0,1,9) and pn==0 and position==39
            assert s[0]==3 and s[1]==2 and p==39 and delta==-2
            assert pn-p==22*delta+5
            assert pn-23+22*(58-position)==5*79
            edges.append(dict(source=s,potential=p,port=port,target=z,
                nextPotential=pn,delta=delta,position=position))
    assert len(edges)==32
    return edges

def ordinary_control(label,P0,neutral,outer,inner,extra):
    Q=neutral+3
    J=d.correlated(d.post_prefix(0,P0)+d.buffer(4),Q,d.initial_cap())
    digits=d.digits(d.mwtm(4,J,outer,inner))
    contact=cap_failure=clock_failure=None
    snapshots=[]
    expected=88*outer+79
    for t in range(expected+extra+1):
        phase=(5+t)%8
        word=d.add(digits,digits[::-1])
        bad=next((i for i,(x,y) in enumerate(zip(word,d.B(phase))) if x!=y),None)
        if bad is not None and cap_failure is None:
            cap_failure=dict(t=t,offset=t-expected,position=bad,
                actual=word[bad],expected=d.B(phase)[bad],phase=phase)
        if contact is None:
            pos,state=first_boundary(word,phase,[d.U(j) for j in range(8)],39)
            if pos<41:
                contact=dict(t=t,position=pos,state=state,prefix=word[:41])
                assert t==expected and pos==39 and state==(4,0,1,9)
                assert word[:41]==d.B(4)+[1,9]
            else:
                assert bad is None
        following=d.digits(word)
        actual_clock=len(following)-len(digits)
        if actual_clock!=d.growth(phase) and clock_failure is None:
            clock_failure=dict(t=t,offset=t-expected,phase=phase,
                actual=actual_clock,expected=d.growth(phase))
        if expected<=t<=expected+8:
            snapshots.append(dict(t=t,phase=phase,prefix=word[:45],
                capMismatch=bad,actualClock=actual_clock))
        digits=following
    assert contact['t']==expected
    return dict(label=label,neutral=neutral,literalNeutral=Q,outer=outer,
        inner=inner,contact=contact,firstCapMismatch=cap_failure,
        firstClockMismatch=clock_failure,followedAfterContact=extra,snapshots=snapshots)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--receipt',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    args=ap.parse_args()
    edges=classify(read_json(args.receipt))
    controls=[]
    for label,P in [('U0_plus_7',d.U(0)+[7]),
                    ('uniform_empty_A',d.U(0)+[16,4,7])]:
        for q,a,k in [(0,1,0),(9,1,2),(0,2,0),(9,3,2)]:
            controls.append(ordinary_control(label,P,q,a,k,24))
    result=dict(status='COMPUTATIONAL_EVIDENCE_ONLY',sourcePin=d.SOURCE_PIN,
        source='existing943-row closed certificate; no new census',
        contactEdges=edges,uniqueTarget=[4,0,1,9],targetPotential=0,
        targetPosition=39,contactTime='88*outer+79',controls=controls)
    args.out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'edges':len(edges),'controls':len(controls),
        'contactTimes':[x['contact']['t'] for x in controls],
        'capFailureOffsets':[x['firstCapMismatch'] for x in controls],
        'clockFailureOffsets':[x['firstClockMismatch'] for x in controls]}))
if __name__=='__main__':
    main()
