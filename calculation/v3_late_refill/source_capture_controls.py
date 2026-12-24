#!/usr/bin/env python3
"""Direct ordinary-seed controls for the protected-front capture coordinates.

All assertions are finite computational evidence. The Lean source bridge
must justify the symbolic formulas with the exact wordIter alignment.
"""
import argparse
import json
from pathlib import Path
import full_correlated_trace as d
from audit_recovered_capture import first_boundary


def controls():
    results=[]
    for label,P0,extra,neighbor in [
        ('U0_plus_7',d.U(0)+[7],43,9),
        ('uniform_empty_A',d.U(0)+[16,4,7],45,8)]:
        P4=d.post_prefix(0,P0)+d.buffer(4)
        R4=d.initial_cap()
        for Q,a,k in [(0,0,0),(1,0,0),(243,2,120),(243,8,120)]:
            J=d.correlated(P4,Q,R4)
            raw=d.mwtm(4,J,a,k)
            digits=d.digits(raw)
            actual_source_word=d.add(digits,digits[::-1])
            position,state=first_boundary(actual_source_word,5,[d.U(t) for t in range(8)],39)
            assert len(J)==Q+extra
            assert d.norm(raw,0)[1]==1
            assert len(digits)==83+40*a+2*(Q+extra)+6*k
            assert position==58+20*a
            assert state==(5,19,9,neighbor)
            assert actual_source_word[:position]==d.B(5)+d.U(5)*a+d.U(5)[:19]
            assert actual_source_word[position-2:position+2]==[8,12,9,neighbor]
            assert position+2<=len(digits)//2
            results.append({'label':label,'literalNeutral':Q,'outer':a,'inner':k,
                'raw4JunctionLength':len(J),'ordinarySeedDigitsLength':len(digits),
                'ordinarySourcePhase':5,'firstDefectPosition':position,
                'windowStart':position-2,'windowEndExclusive':position+2,
                'firstHalfLength':len(digits)//2,'state':state,
                'sourcePrefixThroughWindow':actual_source_word[:position+2],
                'allAssertionsPassed':True})
    return {'status':'COMPUTATIONAL_EVIDENCE_ONLY','sourcePin':d.SOURCE_PIN,
        'alignment':'N0=val(raw4); actual pairword pairs(digits(N0))=wordIter(1,raw4), raw phase5',
        'positionFormula':'58+20*a','windowStartFormula':'56+20*a',
        'windowEndExclusiveFormula':'60+20*a',
        'firstHalfFormulaSeven':'84+20*a+Q+3*k',
        'firstHalfFormulaUniform':'86+20*a+Q+3*k','results':results}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--out',type=Path,default=Path(__file__).with_suffix('.json'))
    args=parser.parse_args()
    result=controls()
    args.out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'cases':len(result['results']),
                      'output':str(args.out)}))
