#!/usr/bin/env python3
"""Audit the new feasible table only; no optimizer or minimality proof."""
from pathlib import Path
from collections import Counter
import ast
import hashlib
import json

ROOT = Path(__file__).resolve().parent
LEAN_ROOT = ROOT/'lean' if (ROOT/'lean/P196').is_dir() else ROOT.parents[1]/'lean'
LEAN = LEAN_ROOT/'P196/X07AdaptiveZeros'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_literal(source):
    begin = 'private def frontPairWidthTable : List (List (List Nat)) :='
    before, rest = source.split(begin,1)
    literal, after = rest.split('\ndef frontPairWidthPotential',1)
    return ast.literal_eval(literal.strip()), before+begin, after


def main():
    data = ROOT/'front_pair_minimal_potential.json'
    raw = data.read_bytes()
    report = json.loads(raw)
    table = report['potential_outer_near_far']
    source_path = LEAN/'FrontPairPotential.lean'
    source_raw = source_path.read_bytes()
    table_from_lean, header, footer = parse_literal(source_raw.decode())
    assert table == table_from_lean
    assert len(table)==18 and all(len(a)==19 for a in table)
    assert all(len(p)==19 for a in table for p in a)
    assert all(type(x) is int and 0<=x<=28 for a in table for p in a for x in p)

    old_source = ROOT/'verification/FrontPairReview_sources/FrontPairPotential_2bc64cd.lean'
    assert sha(old_source)=='347abe89ae150fef2da0e45ea1284ee1b1366debdff5d8efe0bd343c7c1b4a31'
    old, old_header, old_footer = parse_literal(old_source.read_text())
    assert all(table[a][p][f]<=old[a][p][f] for a in range(18) for p in range(19) for f in range(19))
    assert header == old_header
    expected_footer = old_footer.replace('frontPairWidthPotential 8 3 8=10','frontPairWidthPotential 8 3 8=0').replace('frontPairWidthPotential 8 5 13=14','frontPairWidthPotential 8 5 13=0')
    for a in range(1,19):
        expected_footer = expected_footer.replace(
            f'private theorem budget_{a} : FrontPairBudgetAt {a} := by decide',
            f'private theorem budget_{a} : FrontPairBudgetAt {a} := by unfold FrontPairBudgetAt; decide')
    expected_footer = expected_footer.replace('List.not_mem_nil, false_or] at ha',
                                              'List.not_mem_nil, false_or, or_assoc] at ha')
    assert footer == expected_footer

    def H(a,p,f):
        return table[max(a-1,0)][p][f]

    slack = Counter()
    for a in range(1,19):
        for p in range(19):
            for f in range(19):
                for d in (0,1):
                    for e in (0,1):
                        g=(a+d)//10
                        o=2*a+d if g==0 else a%10+1
                        c=(f+e)//10
                        b=(p+c)//10
                        near=(p+c)%10+p%10
                        if g==0:
                            if b==1:
                                pn,fn=1,near
                            else:
                                pn,fn=near,(f+e)%10+(f+p//10)%10
                        else:
                            pn,fn=p%10+b,(p+c)%10+(f+p//10)%10
                        assert 1<=o<=18 and 0<=pn<=18 and 0<=fn<=18
                        E=2*(1-g)*b+g
                        s=H(a,p,f)+17*g-7*E-H(o,pn,fn)
                        assert s>=0,(a,p,f,d,e,s)
                        slack[s]+=1
    assert sum(slack.values())==25992

    cases=[]
    for a in range(10):
        for p in range(19):
            for f in range(19):
                for e in (0,1):
                    if (p+(f+e)//10)//10==1:
                        assert H(a,p,f)>=14,(a,p,f,e,H(a,p,f))
                        cases.append(H(a,p,f))
    assert len(cases)==3610 and min(cases)==14
    assert H(8,3,8)==0 and H(8,5,13)==0
    assert source_raw==source_path.read_bytes() and raw==data.read_bytes()
    output={
      'status':'PASS: independently recomputed complete arithmetic domain and exact Lean table mapping; compilation/replay pending',
      'source_sha256':{'lean/P196/X07AdaptiveZeros/FrontPairPotential.lean':sha(source_path),
                       'front_pair_minimal_potential.json':sha(data),
                       'verification/FrontPairReview_sources/FrontPairPotential_2bc64cd.lean':sha(old_source),
                       'front_pair_minimal_source_review.py':sha(Path(__file__)),
                       'lean/P196/X07AdaptiveZeros/FrontPairModel.lean':sha(LEAN/'FrontPairModel.lean'),
                       'lean/P196/X07AdaptiveZeros/FrontPairJoint.lean':sha(LEAN/'FrontPairJoint.lean')},
      'table':{'shape':[18,19,19],'entries':6498,'range':[0,28],
               'mapping':'a-1,near,far; Nat a=0 aliases first plane only in bounds/consumption APIs',
               'pointwise_le_old':True,'strict_lowerings':sum(table[a][p][f]<old[a][p][f] for a in range(18) for p in range(19) for f in range(19)),
               'proof_interface_changes':'Only table integers, two initial values 10/14 to0/0, explicit unfolding before the18 private decide proofs, and or_assoc in the finite case split. The mathematical edge and consumption interfaces are unchanged.'},
      'edge_check':{'count':25992,'slack_histogram':dict(sorted(slack.items())),
                    'all_successors_in_domain':True,'inequality':'7*E+H(next)<=H(current)+17*g'},
      'consuming_singleton':{'cases':len(cases),'minimum':min(cases),'a_zero_alias_checked':True},
      'initial_values':{'H(8,3,8)':H(8,3,8),'H(8,5,13)':H(8,5,13),'sum':0},
      'scope':['Feasibility and endpoint values only; no Lean-verified global minimality claim.',
               'No graph expansion, optimizer rerun, or ordinary realization search.',
               'The physical and return consumers remain separate source-bound proof obligations.'],
      'gaps_found':[]}
    target=ROOT/'verification/FrontPairMinimalPotential.repaired_source_review.json'
    target.write_text(json.dumps(output,indent=2)+'\n')
    print(json.dumps({'path':str(target),'sha256':sha(target),'source_sha256':sha(source_path),
                      'edges':25992,'consuming_cases':len(cases),'initial_sum':0}))


if __name__=='__main__':
    main()
