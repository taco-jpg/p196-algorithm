#!/usr/bin/env python3
"""Independent source-bound audit; no optimizer and no Lean invocation.

The potential is parsed from the actual Lean literal, then every admitted
edge is recomputed without importing the search/probe implementation.
This is a semantic/computational review, not a replacement kernel receipt.
"""
from pathlib import Path
from collections import Counter
import ast
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
LEAN_ROOT = ROOT / 'lean' if (ROOT / 'lean/P196').is_dir() else ROOT.parents[1] / 'lean'
LEAN = LEAN_ROOT / 'P196/X07AdaptiveZeros'
DEPS = ROOT / 'verification/FrontPairReview_sources'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    source = (LEAN / 'FrontPairPotential.lean').read_text()
    literal = source.split('private def frontPairWidthTable : List (List (List Nat)) :=', 1)[1]
    literal = literal.split('\ndef frontPairWidthPotential', 1)[0].strip()
    table = ast.literal_eval(literal)
    assert len(table) == 18
    assert all(len(plane) == 19 for plane in table)
    assert all(len(row) == 19 for plane in table for row in plane)
    assert all(type(x) is int and 0 <= x <= 28 for plane in table for row in plane for x in row)
    proposal = json.loads((ROOT / 'front_pair_potential_search.json').read_text())
    assert table == proposal['potential_outer_near_far']
    assert 'frontPairWidthTable.getD (a-1) []' in source
    assert '.getD p []).getD f 0' in source

    def potential(a, p, f):
        # Lean Nat subtraction is truncated; a=0 aliases the a=1 plane.
        assert 0 <= a <= 18 and 0 <= p <= 18 and 0 <= f <= 18
        return table[max(a-1, 0)][p][f]

    edge_count = 0
    slack_histogram = Counter()
    for a in range(1, 19):
        for p in range(19):
            for f in range(19):
                for d in (0, 1):
                    for e in (0, 1):
                        # Independent arithmetic transcription of shared Lean definitions.
                        g = (a+d)//10
                        a_next = 2*a+d if g == 0 else a % 10+1
                        c = (f+e)//10
                        b = (p+c)//10
                        emitted_near = (p+c) % 10+p % 10
                        if g == 0 and b == 1:
                            p_next, f_next = 1, emitted_near
                        elif g == 0:
                            p_next = emitted_near
                            f_next = (f+e) % 10+(f+p//10) % 10
                        else:
                            p_next = p % 10+b
                            f_next = (p+c) % 10+(f+p//10) % 10
                        assert g in (0, 1) and c in (0, 1) and b in (0, 1)
                        assert 1 <= a_next <= 18 and 0 <= p_next <= 18 and 0 <= f_next <= 18
                        er = 2*(1-g)*b+g
                        slack = potential(a,p,f)+17*g-7*er-potential(a_next,p_next,f_next)
                        assert slack >= 0, (a,p,f,d,e,slack)
                        slack_histogram[slack] += 1
                        edge_count += 1
    assert edge_count == 25992

    consuming_count = 0
    consuming_min = 28
    for a in range(10):
        for p in range(19):
            for f in range(19):
                for e in (0,1):
                    if (p+(f+e)//10)//10 == 1:
                        h = potential(a,p,f)
                        assert 14 <= h
                        consuming_count += 1
                        consuming_min = min(consuming_min,h)

    table_source = (DEPS / 'Table.lean').read_text()
    row_line = next(line for line in table_source.splitlines() if re.match(r'\s*\| 16 =>',line))
    row_parts = re.fullmatch(r'\s*\| 16 => ⟨(\[[^\]]*\]),(\d+),(\[[^\]]*\]),(\d+),(\[[^\]]*\]),(\d+)⟩',row_line)
    assert row_parts
    low, middle, high = (ast.literal_eval(row_parts.group(i)) for i in (1,3,5))
    x,y,cut = (int(row_parts.group(i)) for i in (2,4,6))
    assert (len(low),len(middle),len(high),x,y,cut) == (7,9,8,0,0,7)
    assert low[6]+high[1] == 8
    assert middle[1]+middle[8] == 13
    assert potential(8,3,8) == 10 and potential(8,5,13) == 14

    verified = json.loads((DEPS / 'dependency_pins.json').read_text())
    reused = {}
    for module,name in [('P196.PaperRegularNoReturn.Table','Table.lean'),
                        ('P196.PaperRegularNoReturn.Schema','Schema.lean'),
                        ('P196.PaperRegularFamily.Definitions','Definitions.lean')]:
        expected = verified['dependency_source_sha256'][module]
        assert digest(DEPS/name) == expected
        reused[module] = expected

    names = ['FrontPairPotential.lean','FrontPairInitial.lean','FrontPairModel.lean',
             'FrontPairJoint.lean','PhasePotential.lean','Application.lean']
    paths = [LEAN / name for name in names]
    paths += [DEPS / name for name in ['Table.lean','Schema.lean','Definitions.lean']]
    paths += [DEPS / 'dependency_pins.json']
    paths += [ROOT / 'front_pair_potential_search.json',Path(__file__)]
    report = {
        'status': 'PASS: independent exact-source semantic and finite arithmetic audit; hosted Lean receipt pending',
        'source_sha256': {str(Path('lean') / path.relative_to(LEAN_ROOT)) if path.is_relative_to(LEAN_ROOT)
                          else str(path.relative_to(ROOT)):digest(path) for path in paths},
        'table': {'shape':[18,19,19],'entries':6498,'mapping':'table[max(a-1,0)][p][f]',
                  'matches_root_proposal':True,'valid_edge_defaults_used':False,
                  'range':[min(x for plane in table for row in plane for x in row),
                           max(x for plane in table for row in plane for x in row)]},
        'edges': {'count':edge_count,'all_targets_admissible':True,'slack_histogram':dict(sorted(slack_histogram.items())),
                  'inequality':'7*E + H(next) <= H(current) + 17*g',
                  'normalization':'E=2*(1-g)*b+g; adding left and right costs gives 2*((1-g)*(bL+bR)+g), so the pair charge is 14*erosion + S(next) <= S(current)+34*g'},
        'consuming_singleton': {'checked_cases':consuming_count,'minimum_old_potential':consuming_min,
                  'domain':'a=0..9,p/f=0..18,e=0/1; (p+(f+e)/10)/10=1',
                  'physical_use':'Actual nongrowth gives a<=9. One consuming boundary alone pays the entire fourteen-unit loss. The finite statement needs no false span>=2 singleton emission identity.',
                  'a_zero':'Allowed only by boundedness/consumption statements; alias of first table plane is explicitly checked. Edge inequality requires a>0.'},
        'initial': {'phase':16,'column_indices':[6,'r+1'],'values':[8,13],
                  'all_width_derivation':'For r>=20, low/zero/middle/zero/high offsets are 0,7,r,r+9,2r+2 and length is 2r+10. Reflection of 6 is 2r+3, hence low[6]+high[1]=2+6=8. Reflection of r+1 is r+8, hence middle[1]+middle[8]=8+5=13.',
                  'initial_front_states':[[8,3,8],[8,5,13]],'initial_potentials':[10,14],'initial_sum':24,
                  'reused_phase_source_ref':'00886692c97c16b1e305ec40735a494a4a2ade2b'},
        'phase_dependencies_match_verified_receipt':reused,
        'scope': ['No optimizer rerun and no new recurrence or ordinary orbit claim.',
                  'Root Lean files were read without modification.',
                  'The all-time physical aggregate proof is separately owned; this review certifies its table and initial-data inputs only.'],
        'gaps_found':[]
    }
    out = ROOT / 'verification/FrontPairPotential_Initial.source_review.json'
    out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':report['status'],'edges':edge_count,'consuming_cases':consuming_count,
                      'source':str(out),'sha256':digest(out)}))


if __name__ == '__main__':
    main()
