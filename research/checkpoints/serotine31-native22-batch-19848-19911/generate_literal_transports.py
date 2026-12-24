#!/usr/bin/env python3
"""Transport an existing normalized proof; no compiler or solver invocation."""
from pathlib import Path
import json
import generate_sources as gen
import generate_transports as transport
import generate_split_transports as split
ROOT,PREFIX,MODROOT=gen.ROOT,gen.PREFIX,gen.MODROOT
LITERAL_SOURCE=Path('/workspace/scratch/41adaf5a294f/post_v13_defect_delta/local_lean/P196/FoldedDFAMonitor/Native22Refutation/LiteralRup.lean')

def main():
    audit,steps,rep_of,mappings=gen.load_inputs()
    modules=[]
    for sid in steps:
        if rep_of[sid]!=19463:
            continue
        mapping=dict(mappings[sid])
        assert set(mapping)=={224,4894,5146}
        normalized=[(1,mapping[224]-1),(2,mapping[4894]-1),(3,mapping[5146]-1)]
        api={'local_formula':'(firstLiteralClauses.map DefaultClause.clause)',
             'unsat_endpoint':'first_literal_unsat'}
        lines,rec=transport.body(steps[sid],19463,mappings[sid],api)
        pos=lines.index('open Std.Sat')+1
        lines[pos:pos]=['open Std.Tactic.BVDecide','open LRAT.Internal']
        start=lines.index('def rename (v : Nat) : Nat :=')
        stop=lines.index('theorem localFormula_relabel :')
        replacement=['def rename (v : PosFin 4) : Nat :=']
        replacement += [f'  if v.1 == {dense} then {target} else' for dense,target in normalized]
        replacement += ['  0','']
        lines[start:stop]=replacement
        rec.update({'proof_method':'CNF.unsat_relabel of existing normalized first_literal_unsat',
                    'normalized_domain':'PosFin 4',
                    'normalized_first_to_original_zero_based':[[1,223],[2,4893],[3,5145]],
                    'normalized_to_target_zero_based':normalized,
                    'original_representative_saved_id':19463})
        modules.append(split.emit_module(sid,lines,rec,[MODROOT+'.LiteralRup','Std.Sat.CNF.Relabel'],'Literal'))
    assert [m['saved_actions'][0] for m in modules]==[19849,19850,19851,19852,19861,19862]
    source=LITERAL_SOURCE.read_bytes()
    report={'schema':'p196-saved-rup-normalized-first-transport-v1','status':'GENERATED_UNCOMPILED',
            'generator_sha256':gen.sha(Path(__file__).read_bytes()),
            'independent_audit_sha256':gen.AUDIT_HASH,'input_sha256':audit['input_sha256'],
            'dependencies':[{'module':MODROOT+'.LiteralRup','path':str(LITERAL_SOURCE),
                             'source_sha256':gen.sha(source),'source_bytes':len(source),
                             'endpoint':PREFIX+'.first_literal_unsat',
                             'status':'EXACT_ACCEPTANCE_RECEIPTS_REQUIRE_OWNER_INTAKE'}],
            'modules':modules,'summary':{'actions':6,'modules':6,'endpoints':18},
            'scope':'Six exact local implications using a prior normalized proof; no global-refutation result.'}
    gen.save(ROOT/'data/generation_literal.json',report)
    print(json.dumps(report['summary'],indent=2))
if __name__=='__main__':
    main()
