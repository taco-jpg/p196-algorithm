#!/usr/bin/env python3
"""Emit exact CNF.relabel transports, with no compiler or solver invocation.

An external API JSON may supply accepted original-source bindings. Passing a
binding does not assert it was accepted: source/object/replay intake is separate.
"""
import argparse
import json
from pathlib import Path
import generate_sources as gen

ROOT, PREFIX, MODROOT = gen.ROOT, gen.PREFIX, gen.MODROOT

def body(step, representative, mapping, api):
    sid=step['saved_id']
    ns=f'{PREFIX}.SavedStep{sid}Direct'
    hints=step['hint_clauses']
    lines=[f'namespace {ns}','open Std.Sat',f'open {PREFIX}',
           'set_option autoImplicit false','set_option Elab.async false',
           'set_option maxRecDepth 100000','set_option maxHeartbeats 4000000','',
           f'def savedLearnedId : Nat := {sid}',
           'def savedHintIds : List Nat := ['+', '.join(map(str,step['saved_hints']))+']','']
    lines += [f'def hint{i:03d} : CNF.Clause Nat := {gen.direct.clause(c)}' for i,c in enumerate(hints)]
    lines += ['', 'def savedHints : CNF Nat :=',
              '  ['+', '.join(f'hint{i:03d}' for i in range(len(hints)))+']',
              f'def savedLearned : CNF.Clause Nat := {gen.direct.clause(step["learned_clause"])}',
              'def localFormula : CNF Nat := savedHints ++ negUnits savedLearned','',
              '/-- Total renaming of zero-based original variable identifiers. -/',
              'def rename (v : Nat) : Nat :=']
    lines += [f'  if v == {v-1} then {w-1} else' for v,w in mapping]
    lines += ['  0','','theorem localFormula_relabel :',
              f'    CNF.relabel rename {api["local_formula"]} = localFormula := by',
              '  rfl','','theorem saved_local_unsat : CNF.Unsat localFormula := by',
              '  rw [← localFormula_relabel]',
              f'  exact CNF.unsat_relabel rename {api["unsat_endpoint"]}','',
              'theorem saved_clause_entailment : EntailsClause savedHints savedLearned :=',
              '  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat','',
              '#print axioms localFormula_relabel','#print axioms saved_local_unsat',
              '#print axioms saved_clause_entailment',f'end {ns}','']
    record={'saved_id':sid,'representative_saved_id':representative,'kind':'transport',
            'saved_hint_ids':step['saved_hints'],'hint_count':len(hints),
            'global_clause_index':sid-1,
            'sequence_learned_index':step['sequence_learned_index_zero_based'],
            'renaming_saved_variables':mapping,'renaming_default_nat':0,
            'endpoints':[ns+'.'+e for e in ['localFormula_relabel','saved_local_unsat','saved_clause_entailment']]}
    return lines,record

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--external-api',type=Path)
    args=p.parse_args()
    audit,steps,rep_of,mappings=gen.load_inputs()
    api={sid:{'module':MODROOT+f'.SavedRupDirect{sid}',
              'local_formula':PREFIX+f'.SavedStep{sid}Direct.localFormula',
              'unsat_endpoint':PREFIX+f'.SavedStep{sid}Direct.saved_local_unsat'} for sid in gen.REPS}
    dependencies=[]
    if args.external_api:
        dependencies=json.loads(args.external_api.read_text())['dependencies']
        for entry in dependencies:
            assert entry['saved_id'] in gen.EXTERNAL
            assert all(k in entry for k in ['module','local_formula','unsat_endpoint'])
            api[entry['saved_id']]=entry
    internal=[s for s in steps if s!=rep_of[s] and rep_of[s] in gen.REPS]
    selections=[('Internal',internal)]
    for rid in gen.EXTERNAL:
        if rid in api:
            selections.append((f'External{rid}',[s for s in steps if rep_of[s]==rid]))
    modules=[]
    for kind,ids in selections:
        for off in range(0,len(ids),16):
            group=ids[off:off+16]
            imports=list(dict.fromkeys([api[rep_of[s]]['module'] for s in group]+['Std.Sat.CNF.Relabel']))
            name=f'SavedRup{kind}Transport{group[0]}_{group[-1]}'
            module=MODROOT+'.'+name
            lines=[*(f'import {m}' for m in imports),'',
                   '/-! Exact local saved-action transports with original literal formulas.',
                   'Global entailment of the hint clauses is a separate obligation. -/','']
            entries=[]
            for sid in group:
                emitted,record=body(steps[sid],rep_of[sid],mappings[sid],api[rep_of[sid]])
                lines += emitted
                entries.append(record)
            raw='\n'.join(lines).encode()
            path='lean/'+module.replace('.','/')+'.lean'
            gen.put(ROOT/path,raw)
            modules.append({'module':module,'path':path,'source_sha256':gen.sha(raw),
                            'source_bytes':len(raw),'kind':'transport','saved_actions':group,
                            'representative_saved_ids':sorted(set(rep_of[s] for s in group)),
                            'endpoints':[e for r in entries for e in r['endpoints']],
                            'imports':imports,'steps':entries,'status':'GENERATED_UNCOMPILED'})
    direct=json.loads((ROOT/'data/generation_direct.json').read_text())
    all_modules=direct['modules']+modules
    covered=sorted(s for m in all_modules for s in m['saved_actions'])
    report={'schema':'p196-saved-rup-shape-reuse-generation-v1','status':'GENERATED_UNCOMPILED',
            'generator_sha256':gen.sha(Path(__file__).read_bytes()),
            'direct_manifest_sha256':gen.sha((ROOT/'data/generation_direct.json').read_bytes()),
            'independent_audit_sha256':gen.AUDIT_HASH,'input_sha256':audit['input_sha256'],
            'dependencies':dependencies,'modules':all_modules,
            'summary':{'range':[gen.FIRST,gen.LAST],'action_count':64,'shape_count':12,
                       'new_direct_proofs':8,'generated_actions':len(covered),
                       'pending_actions':[s for s in steps if s not in covered],
                       'source_bytes':sum(m['source_bytes'] for m in all_modules),
                       'endpoints':sum(len(m['endpoints']) for m in all_modules)},
            'scope':'Exact local implications. No compiler, solver, compactCore refutation or P196 verdict.'}
    target=ROOT/('data/generation.json' if args.external_api else 'data/generation_internal.json')
    gen.save(target,report)
    print(json.dumps(report['summary'],indent=2))

if __name__=='__main__':
    main()
