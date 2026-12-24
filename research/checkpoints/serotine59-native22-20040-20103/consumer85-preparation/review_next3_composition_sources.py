#!/usr/bin/env python3
"""Bounded composition review; reuse existing proof reviews, execute no Lean."""
from pathlib import Path
import hashlib
import json
import re
import tarfile

W = Path('/workspace/scratch/e7d374d77b0e/work59')
checks = []
def check(value, name):
    if not value:
        raise AssertionError(name)
    checks.append(name)
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def canonical(value):
    return sha(json.dumps(value,sort_keys=True,separators=(',',':')).encode())
def record(path):
    raw=path.read_bytes()
    return {'path':str(path),'bytes':len(raw),'sha256':sha(raw)}

specs = [
    ('bindings27','drafts/SavedRup20040_20103OriginalBindingsRemaining27.lean.txt',
     'abd8007c0580b4a768d9af0999f6f2ab96d113d8516149567a78214bc6e93873',81),
    ('block64','drafts/SavedRup20040_20103OriginalBlock64.lean.txt',
     'a74c9551cf1c6fcfe45a9b2030a59f3ba5f35d39bcde4ce6150364fef4607cc9',2),
    ('core64v2','drafts/core64_v2/SavedRup20040_20103OriginalCore64.lean.txt',
     '3eb9b34bf785d876796213e83536a230c00293de654488e9ddabaf86cb101b1f',2),
]
texts,inputs,endpoints={},{},{}
for name,relative,pin,count in specs:
    path=W/relative;raw=path.read_bytes();text=raw.decode()
    check(sha(raw)==pin,'Frozen source '+name)
    namespace=re.search(r'^namespace (\S+)$',text,re.M).group(1)
    declarations=[namespace+'.'+n for n in re.findall(r'^theorem (\w+)',text,re.M)]
    prints=[n if '.' in n else namespace+'.'+n for n in re.findall(r'^#print axioms (\S+)$',text,re.M)]
    check(declarations==prints and len(declarations)==len(set(declarations))==count,
          'Exact public declaration/audit endpoints '+name)
    texts[name],inputs[name],endpoints[name]=text,record(path),declarations
check(sum(map(len,endpoints.values()))==85,'Total85 public theorem endpoints')

prior_path=W/'reviews/core64_v2_independent_source_review.json'
prior_raw=prior_path.read_bytes()
check(sha(prior_raw)=='f7d1b15e08b7ebaa9e1c6df46a1f300a4c2f19fe1be68ad654b9fb94aed7b125',
      'Reuse exact prior297 source review')
prior=json.loads(prior_raw);partition=prior['full64_partition']
check(prior['checks_passed']==prior['checks_total']==297 and not prior['failures'],
      'Prior source review has no failed checks')
check(len(partition)==64 and all(row['core64_slot']==j and row['saved_action']==20040+j
      and row['original_learned_index']==577+j for j,row in enumerate(partition)),
      'Full64 original map from prior verified source review')
remaining=[row for row in partition if row['family']=='Remaining27']
check(len(remaining)==27 and [row['family_slot'] for row in remaining]==list(range(27)),
      'Exact27 complement positions')

binding=texts['bindings27']
action_rows=re.findall(r'^theorem action_(\d+)_exact : learnedAction \(⟨(\d+), by decide⟩ : Fin 11649\) = \.addRup (\d+)',binding,re.M)
check([(int(a),int(i),int(b)) for a,i,b in action_rows]
      ==[(row['saved_action'],row['original_learned_index'],row['saved_action']) for row in remaining],
      'Remaining27 action IDs match original learned indices')
for row in remaining:
    action,index=row['saved_action'],row['original_learned_index']
    formula=re.search(r'^theorem formula_'+str(action)+r'_exact :(.*?)(?=\n\ntheorem)',binding,re.M|re.S).group(1)
    unsat=re.search(r'^theorem original_local_unsat_'+str(action)+r' :(.*?)(?=\n\n(?:/--|#print)|\nend)',binding,re.M|re.S).group(1)
    check(re.findall(r'⟨(\d+), by decide⟩',formula)==[str(index),str(index)]
          and 'SavedStep'+str(action)+'Direct.localFormula' in formula,
          'Original full-formula interface '+str(action))
    check(re.findall(r'⟨(\d+), by decide⟩',unsat)==[str(index),str(index)]
          and 'rw [formula_'+str(action)+'_exact]' in unsat
          and 'exact SavedStep'+str(action)+'Direct.saved_local_unsat' in unsat,
          'Original UNSAT transport interface '+str(action))

block=texts['block64']
refs=re.findall(r'exact SavedRup20040_20103OriginalBindings(37|Remaining27)\.original_local_unsat_(\d+)',block)
check([(family,int(action)) for family,action in refs]
      ==[('37' if row['family']=='Core37' else 'Remaining27',row['saved_action']) for row in partition],
      'Block64 imports each of64 cases from the correct family in order')
check(block.count('refine Fin.cases ?_ ?_')==64 and '∀ j : Fin 64,' in block
      and block.count('577 + j.val')>=4 and 'exact Fin.elim0 j' in block,
      'Finite64 coverage and original index expression')
check('by_cases h : i.val < 640' in block
      and re.search(r'hint_indices_prior_of_range 512 128\s+SavedHintOrder.range004_checked i \(by omega\) h',block)
      and re.search(r'hint_indices_prior_of_range 640 128\s+SavedHintOrder.range005_checked i \(by omega\) \(by omega\)',block)
      and 'have hhi : i.val < 641' in block,
      'Range004 handles577..639; range005 handles640')

original111=W/'original_bindings37_delivery/original_bindings37_ci.tar.gz'
check(sha(original111.read_bytes())=='49795d160a38204df57e29475ef32804cfdb959fc05368875b4b9e73844768b9',
      'Original111 accepted-input archive pin')
with tarfile.open(original111,'r:gz') as archive:
    closure_raw=archive.extractfile('provenance/accepted_global_closure.json').read()
    closure=json.loads(closure_raw)
    original37=archive.extractfile('sources/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20040_20103OriginalBindings37.lean.txt').read().decode()
check(re.search(r'theorem action_20103_exact : learnedAction \(⟨640, by decide⟩ : Fin 11649\) = \.addRup 20103',original37),
      'Final action20103 really has accepted original index640')
hint_modules={}
for row in closure['modules']:
    if row['module'].endswith(('SavedHintOrderCore','SavedHintOrder.Part004','SavedHintOrder.Part005')):
        check(row['status']=='EXACT_COMPILER_OFFICIAL_REPLAY_IMPORTED_AUDIT',
              'Existing accepted hint-order module '+row['module'])
        hint_modules[row['module']]={
            'source':{k:row['source'][k] for k in ['sha256','bytes']},
            'object':{k:row['object'][k] for k in ['sha256','bytes']},
            'endpoints':row['endpoints'],
            'original_evidence_pins':[{k:e[k] for k in ['original_path','sha256','bytes']} for e in row['evidence'] if e['original_path'].endswith('receipt.json')],
        }
check(len(hint_modules)==3,'Both accepted hint ranges and common range interface retained')

core=texts['core64v2']
check(re.search(r'def originalIndex \(j : Fin 64\) : Fin 11649 :=\s+⟨577 \+ j.val,',core),
      'Core64 uses the same original index')
slots=[int(s) for s in re.findall(r'Fin.cases \(⟨(\d+), by decide⟩ : Fin 64\)',core)]
check(slots==[row['core64_slot'] for row in remaining], 'Core64 Remaining27 selector matches exact complement')
check('SavedRup20040_20103OriginalBlock64.original_local_unsat_all (remainingSlot j)' in core,
      'Remaining semantic transport consumes original full local formula')
check('savedClause_initial_entailed ⟨k, remaining_hints_initial j k hk⟩' in core
      and '(hints := (savedHintIndices (originalIndex (remainingSlot j))).map savedClause)' in core,
      'Semantic transport uses initial saved-clause entailment without extra premises')
for theorem in ['original_hints_initial','original_core_entails_all']:
    start=core.index('theorem '+theorem+' (j : Fin 64) :')
    end=core.find('\ntheorem ',start+1)
    body=core[start:end if end!=-1 else len(core)]
    core_calls=re.findall(r'SavedRup20040_20103OriginalCore37\.'+theorem+r' ⟨(\d+), by decide⟩',body)
    check([int(n) for n in core_calls]==list(range(37)),'Exactly37 accepted case consumers '+theorem)
    check(body.rfind('OriginalCore37.'+theorem+' ⟨36, by decide⟩')
          > body.rfind('remaining_core_entails ⟨26, by decide⟩') if theorem=='original_core_entails_all'
          else body.rfind('OriginalCore37.'+theorem+' ⟨36, by decide⟩')>0,
          'Final index640 uses accepted Core37 case36 '+theorem)

prior_remaining=W/'reviews/remaining27_accepted_gate_independent_review.json'
check(sha(prior_remaining.read_bytes())=='f1d92c428189062d4ff99590065388e82924194515fdaa3382183ad499f210f0',
      'Completed205-check Remaining27 review preserved')
report={
    'schema':'p196-r59-next3-composition-source-review-v1',
    'status':'COMPOSITION_SOURCE_REVIEW_PASS_FROZEN_CHAIN_GATE_REVIEW_PENDING',
    'reviewer':'root/bindings_closure','inputs':inputs,'checks_passed':len(checks),
    'endpoints':endpoints,'endpoint_count':85,'endpoint_sequence_sha256':canonical(sum(endpoints.values(),[])),
    'existing_core64_v2_review':record(prior_path),'existing_remaining27_gate_review':record(prior_remaining),
    'full64_map_sha256':canonical(partition),'remaining27_map':remaining,
    'boundary':{'core64_slot':63,'saved_action':20103,'original_learned_index':640,
                'binding_family':'OriginalBindings37','core37_slot':36,'hint_order_module':'SavedHintOrder.Part005',
                'earlier_indices':[577,639],'earlier_hint_order_module':'SavedHintOrder.Part004'},
    'existing_accepted_hint_order':hint_modules,
    'accepted_closure_manifest_sha256':sha(closure_raw),
    'source_findings':[
        'The bindings module has81 public theorems/prints; Block64 has2; Core64v2 has2. Private helpers and public index definitions are not counted as audited theorem endpoints.',
        'All27 original action/formula/UNSAT triples refer to the same original indices as the exact complement in the prior Core64v2 review. No alternate local proof or repeated initial-hint census was constructed.',
        'The Block64 Fin.cases sequence consumes all64 original UNSAT endpoints in order. Indices577..639 select accepted range004; the unique index640 case selects accepted range005.',
        'The original20103 binding from the exact prior111 input archive explicitly uses index640. Both public Core64v2 case chains reuse Core37 case36 there.',
        'The remaining semantic transport uses the original full local formula from Block64 and initial saved-clause entailment. Its public conclusion has no additional proof assumptions beyond its Fin64 argument.'
    ],
    'review_limits':[
        'Prior accepted Local37, OriginalBindings37 and Core37 proofs were not rerun or reproved.',
        'HintOrder source/object/receipt identities are reused from the exact accepted closure manifest. Original local HintOrder source files are absent after reset; the future exact restoration gate must materialize those pinned bytes.',
        'The three-consumer driver/workflow is not frozen yet. Dependency growth114/116/118/120, prior-object reuse and stage bounds require its separate review.',
        'All three new consumers remain uncompiled in this source-only review.'
    ],
    'native_runs':0,'artifact_downloads':0,'source_mutations':0,'new_lean_proofs':0,
    'review_script_sha256':sha(Path(__file__).read_bytes()),
}
out=W/'reviews/next3_composition_source_review.json'
out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks_passed':len(checks),'report':record(out)},indent=2))
