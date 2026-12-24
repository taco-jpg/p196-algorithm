#!/usr/bin/env python3
"""Generate disjoint literal proof sources from the sole saved physical journal."""
import hashlib,json,pathlib
ROOT=pathlib.Path(__file__).resolve().parent
raw=(ROOT/'diagnostic_run/journal.log').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='c754f9969efe11d75b9f5a3932807fe392482c0b493adb54888210dd36a31f53'
events=[json.loads(s) for s in raw.decode().splitlines() if s.startswith('{')]
rows=[r for r in events if r.get('kind')=='ROOT']
assert len(rows)==292 and [r['index'] for r in rows]==list(range(292))
assert len({tuple(r['root']) for r in rows})==292
assert all(not r['survives228'] and r['first_failure']<16 for r in rows)
out=ROOT/'width8_blocks_v2_sources';out.mkdir(exist_ok=False)
prefix='P196.UniformCapLeftTailDynamics.'
header='namespace UniformCapLeftTailDynamics\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 20000\nset_option maxHeartbeats 4000000\n\n'
targets=[];definitions=[];theorems=[]
def save(name,source,endpoints,imports,requires):
    path=out/(name+'.lean.txt');path.write_text(source)
    targets.append({'module':prefix+name,'source_path':path.name,'source_sha256':hashlib.sha256(source.encode()).hexdigest(),'endpoints':endpoints,'imports':imports,'requires':requires})
for i,start in enumerate(range(0,len(rows),16)):
    name=f'RootEightWidthEightBlock{i:02}'
    definition=f'rootEightWidthEightBlock{i:02}'
    theorem=f'root_eight_width_eight_block{i:02}_checked'
    literal='[\n'+',\n'.join('    '+str(r['root']) for r in rows[start:start+16])+'\n  ]'
    source='import '+prefix+'LeftForwardCheck\n\n'+header
    source+=f'def {definition} : List (List Nat) :=\n  {literal}\n\n'
    source+=f'theorem {theorem} :\n    {definition}.all (fun q => decide (leftSurvivesB 0 0 q 16=false))=true := by\n  decide +kernel\n\n#print axioms {theorem}\nend UniformCapLeftTailDynamics\n'
    save(name,source,['UniformCapLeftTailDynamics.'+theorem],[prefix+'LeftForwardCheck'],[])
    definitions.append(definition);theorems.append(theorem)
names=[r['module'] for r in targets]
source='import '+prefix+'RootEightWidthEightCandidates\n'+'\n'.join('import '+n for n in names)+'\n\n'+header
source+='open N76UniformCapAccounting\n\n'
source+='private theorem root_eight_width_eight_blocks_cover :\n    rootEightWidthEightCandidates =\n      '+' ++\n      '.join(definitions)+' := by\n  decide +kernel\n\n'
source+='private theorem root_eight_width_eight_candidates_checked :\n    rootEightWidthEightCandidates.all\n      (fun q => decide (leftSurvivesB 0 0 q 16=false))=true := by\n  rw [root_eight_width_eight_blocks_cover]\n  simp only [List.all_append,\n    '+',\n    '.join(theorems)+', Bool.true_and]\n\n'
source+='theorem returning_left_root_eight_width_eight_candidate_rejected\n    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)\n    (hroot : Q 0∈rootEightWidthEightCandidates) : False := by\n  have hf : leftSurvivesB 0 0 (Q 0) 16=false :=\n    of_decide_eq_true (List.all_eq_true.mp\n      root_eight_width_eight_candidates_checked (Q 0) hroot)\n  have ht := returning_left_survives_initial 0 Q h 16 (by decide)\n  rw [ht] at hf\n  cases hf\n\n#print axioms returning_left_root_eight_width_eight_candidate_rejected\nend UniformCapLeftTailDynamics\n'
save('RootEightWidthEightRejections',source,['UniformCapLeftTailDynamics.returning_left_root_eight_width_eight_candidate_rejected'],[prefix+'RootEightWidthEightCandidates']+names,names)
composition=(ROOT/'lean/P196/UniformCapLeftTailDynamics/RootEightWidthNine.lean').read_text()
assert hashlib.sha256(composition.encode()).hexdigest()=='055e3a97ef6f091ad633c37384c1f2df39252b97db22ecd25ec897d792e317de'
imports=[line.split()[1] for line in composition.splitlines() if line.startswith('import ')]
endpoints=['UniformCapLeftTailDynamics.'+s for s in ['returning_left_root_eight_width_ge_nine','checked_left_root_eight_width_ge_nine','returning_left_suffix_w62_width_ge_nine','checked_left_suffix_w62_width_ge_nine']]
save('RootEightWidthNine',composition,endpoints,imports,[prefix+'RootEightWidthEightRejections'])
manifest={'schema':'p196-width8-disjoint-block-certificate/v2','status':'SOURCE_PREPARED_UNCOMPILED','prior_failure_source_sha256':'028a319b31d4f9e830855335ce3144606f5f996f049efca25e7b58e1ed90de49','journal_sha256':hashlib.sha256(raw).hexdigest(),'original_query_count':1,'additional_queries':0,'literal_roots':292,'block_count':19,'checked_edges':16,'module_count':len(targets),'endpoint_count':sum(len(t['endpoints']) for t in targets),'targets':targets,'scope':'Same actual uniform-six LEFT ReturningLeftCap0Q, original root suffix[8,6,2]. No First228 or seed196 conclusion.'}
(out/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'manifest_sha256':hashlib.sha256((out/'manifest.json').read_bytes()).hexdigest(),'modules':len(targets),'endpoints':manifest['endpoint_count'],'source_dir':str(out)}))
