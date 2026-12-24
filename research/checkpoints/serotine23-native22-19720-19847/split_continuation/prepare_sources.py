#!/usr/bin/env python3
"""Preserve original five statements; repair only the observed aggregate proof body."""
from pathlib import Path
import copy, difflib, hashlib, json, re, shutil, zipfile
ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent
CONTROL=ROOT/'hosted_preparation'
OLD=BASE/'complete_interface/hosted_preparation'
PREFIX='P196.FoldedDFAMonitor.Native22Refutation.'
LOCAL=PREFIX+'SavedRupGroup19735_19847'
ORIGINAL=BASE/'complete_interface/hosted_intake/run51659608759/original_actions_artifact_17799340135.zip'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def save(path,value):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(value,indent=2,sort_keys=True)+'\n')
def pin(path):
    raw=path.read_bytes();return {'path':str(path),'bytes':len(raw),'sha256':sha(raw)}
def main():
    assert sha(ORIGINAL.read_bytes())=='9f1edb90d320ad7a93759814202388703c84ed8c1e1985ced07a59e8935283d9'
    CONTROL.mkdir(parents=True,exist_ok=True)
    specs=[('grouped','core_hints',1086),('grouped','core',258),('trace_binding',None,896),('global_binding',None,876),('global_binding/aggregate',None,6)]
    modules=[];source_map=[];repair=None
    for folder,kind,count in specs:
        manifest=BASE/folder/'generation.json';g=json.loads(manifest.read_bytes())
        r=next(x for x in g['modules'] if x['kind']==kind) if kind else g
        original=Path(r['source']['path']) if 'source' in r else BASE/folder/r['path']
        raw=original.read_bytes();expected=r['source']['sha256'] if 'source' in r else r['source_sha256']
        assert sha(raw)==expected and len(r['endpoints'])==len(set(r['endpoints']))==count
        candidate=raw
        if kind=='core':
            text=raw.decode();marker='theorem all_saved_consequences :\n    ∀ c ∈ savedLearnedClauses, EntailsClause compactCore c := by\n'
            start=text.index(marker)+len(marker);end=text.index('\ntheorem all_saved_clauses_satisfied',start)
            prior_body=text[start:end]
            assert 'rcases hc with rfl | rfl' in prior_body
            proofs=re.findall(r'^  · exact (Agent104\.[A-Za-z0-9_.]+)$',prior_body,re.M)
            assert proofs==[f'Agent104.DFASafety.Native22Refutation.SavedStep{i}Core.compactCore_entails_savedLearned' for i in range(19720,19848)]
            term='List.forall_mem_nil _'
            for proof in reversed(proofs):term='List.forall_mem_cons.mpr ⟨'+proof+',\n    '+term+'⟩'
            new_body='  unfold savedLearnedClauses\n  exact '+term+'\n'
            changed=text[:start]+new_body+text[end:]
            assert changed[:start]==text[:start] and changed[start+len(new_body):]==text[end:]
            candidate=changed.encode()
            delta=''.join(difflib.unified_diff(text.splitlines(True),changed.splitlines(True),fromfile='original/SavedRup19720_19847Core.lean',tofile='repaired/SavedRup19720_19847Core.lean'))
            (CONTROL/'aggregate_proof_repair.patch.txt').write_text(delta)
            repair={'status':'SOURCE_ONLY_NOT_YET_COMPILED','original_source':pin(original),'new_source_sha256':sha(candidate),'new_source_bytes':len(candidate),'theorem':'Agent104.DFASafety.Native22Refutation.SavedRup19720_19847Core.all_saved_consequences','statement_unchanged':True,'unchanged_prefix_bytes':len(text[:start].encode()),'unchanged_suffix_bytes':len(text[end:].encode()),'original_body_sha256':sha(prior_body.encode()),'new_body_sha256':sha(new_body.encode()),'existing_proof_count':128,'new_theorems':0,'operation':'Replace128-way substitution with direct List.forall_mem_cons.mpr composition ending List.forall_mem_nil.','failure_run_id':51659608759,'failure_log_sha256':'14fec079b461b161dc2a9ff47dc49297e96fd1d4f05ae52e8cdabda9ec23d31d'}
        module=r['module'];relative=Path('lean')/Path(module.replace('.','/')).with_suffix('.lean')
        staged=CONTROL/'sources'/(module.rsplit('.',1)[1]+'.lean.txt');staged.parent.mkdir(exist_ok=True);staged.write_bytes(candidate)
        target=ROOT/relative;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(candidate)
        row={'module':module,'kind':r.get('kind') or 'global_range','path':relative.as_posix(),'source_sha256':sha(candidate),'source_bytes':len(candidate),'imports':[m.decode() for m in re.findall(rb'^import\s+([\w.]+)\s*$',candidate,re.M)],'endpoints':r['endpoints'],'endpoint_count':count,'saved_ids':list(range(19720,19848)),'canonical_source':pin(staged),'original_source':pin(original),'original_generation':pin(manifest),'source_status':'PENDING_STRICT_COMPILE_REPLAY_IMPORTED_AUDIT'}
        assert len(re.findall(rb'^\s*theorem\s+',candidate,re.M))==count
        assert not re.search(rb'\b(sorry|admit|axiom|native_decide|unsafe|run_cmd|run_meta|run_elab|run_tac|implemented_by)\b|#eval|set_option debug\.',candidate)
        modules.append(row);source_map.append({'module':module,'original_sha256':expected,'source_sha256':sha(candidate),'identical_bytes':candidate==raw,'statement_and_endpoint_set_unchanged':True})
    assert sum(r['endpoint_count'] for r in modules)==len({e for r in modules for e in r['endpoints']})==3122
    save(CONTROL/'aggregate_proof_repair.json',repair)
    save(CONTROL/'source_correspondence.json',{'native_invocations':0,'source_only':True,'modules':source_map,'endpoint_count':3122,'original_monolith_preserved':True})
    finish(modules,source_map)

def finish(modules,source_map):
    with zipfile.ZipFile(ORIGINAL) as z:
        accepted=json.loads(z.read('targets/SavedRupGroup19735_19847/ACCEPTED.json'))
        depraw=z.read('targets/SavedRup19720_19847CompleteInterface/dependency_manifest.json');dependency=json.loads(depraw)
        assert len(dependency['import_closure'])==51 and LOCAL in dependency['import_closure']
        group_receipts={s:sha(z.read('targets/SavedRupGroup19735_19847/'+s+'.json')) for s in ['compile','replay','audit']}
        group={'module':LOCAL,'source_sha256':accepted['source_sha256'],'object_sha256':accepted['object_sha256'],'object_bytes':accepted['object_bytes'],'endpoint_count':336,'acceptance_sha256':sha(z.read('targets/SavedRupGroup19735_19847/ACCEPTED.json')),'retention_sha256':sha(z.read('targets/SavedRupGroup19735_19847/retention.json')),'stage_receipts':group_receipts,'dependency_manifest_sha256':accepted['dependency_manifest_sha256'],'original_full_dependency_manifest_sha256':sha(depraw),'generation_sha256':accepted['generation_sha256'],'endpoints':accepted['endpoints'],'saved_ids':accepted['saved_ids']}
    by_module={r['module']:r for r in modules}
    for row in modules:
        closure={}
        def visit(module):
            if not module.startswith('P196.') or module in closure:return
            if module in by_module:
                target=by_module[module];assert modules.index(target)<modules.index(row)
                closure[module]={'source_sha256':target['source_sha256'],'origin':'earlier_split_target'};imports=target['imports']
            else:
                old=dependency['import_closure'][module];source=Path(old['source']['path'])
                if module==LOCAL:source=BASE/'grouped/lean'/Path(module.replace('.','/')).with_suffix('.lean')
                assert sha(source.read_bytes())==old['source']['sha256']
                closure[module]={'source_sha256':old['source']['sha256'],'object_sha256':old['object']['sha256'],'origin':'original_accepted_dependency'}
                imports=re.findall(r'^import\s+([\w.]+)\s*$',source.read_text(),re.M)
            for child in imports:visit(child)
        for module in row['imports']:visit(module)
        row['expected_import_closure']=closure
    old=json.loads((OLD/'plan.json').read_bytes())
    plan={k:copy.deepcopy(old[k]) for k in ['artifacts','checkpoints','supplemental_input','input_inventory_sha256','runtime_restore_helper_sha256','limits']}
    plan.update(schema='p196-root23-five-component-hosted-continuation-v1',repository='taco-jpg/p196-algorithm',activation='DISABLED_PENDING_REVIEW',modules=modules,native_targets=[r['module'] for r in modules],endpoint_count=3122,prior_group=group,source_changes=source_map,p196_verdict=False,dependency_compilations=0,dependency_replays=0,original_failure_preserved=True,ownership='Root23 sole continuation after actual51659608759. Original group113 is accepted input, never a native target.',accepted_group_artifact={'id':17799340135,'name':'serotine23-hosted113-complete-51659608759-1','run_id':51659608759,'head_sha':'0c3f32cbf0c315e0de5c33edff3704007edebb50','bytes':3713014,'sha256':sha(ORIGINAL.read_bytes())})
    plan['limits']['maximum_stage_total_seconds']=18000
    plan['limits']['overall_controller_wall_seconds']=7350
    plan['limits']['individual_driver_wall_seconds']=3900
    plan['limits']['early_overall_deadline_note']='7350seconds may interrupt before five worst-case3600second targets; each accepted target is retained before proceeding.'
    save(CONTROL/'plan.json',plan)
    generation={'schema':'p196-root23-five-component-generation-v1','modules':modules,'endpoint_count':3122,'status':'UNCOMPILED_SOURCE_ONLY'}
    save(ROOT/'generation.json',generation);save(CONTROL/'generation.json',generation)
    for name in ['input_inventory.json','bounded_transport.py','restore_runtime_portable.py']:shutil.copyfile(OLD/name,CONTROL/name)
    (CONTROL/'controllers').mkdir(exist_ok=True)
    shutil.copyfile(OLD/'controllers/grouped_controller_hosted.py.txt',CONTROL/'controllers/grouped_controller_hosted.py.txt')
    for name in ['accepted_prefix.json','upstream_reuse.json']:shutil.copyfile(BASE/'grouped'/name,ROOT/name)
    save(CONTROL/'activation.json',{'enabled':False,'status':'DISABLED_PENDING_INDEPENDENT_REVIEW','sole_route':True,'native_targets':plan['native_targets'],'prior_group_never_reexecuted':True,'expected_workflow_path':'.github/workflows/serotine23-hosted113-complete.yml','allowed_refs':['refs/heads/research/serotine23-hosted113-complete-20261224'],'coordination_reference':''})
    print(json.dumps({'modules':[{k:r[k] for k in ['module','source_sha256','endpoint_count']} for r in modules],'native_invocations':0,'proof_repair':next(r['source_sha256'] for r in modules if r['kind']=='core')},sort_keys=True))

if __name__=='__main__':main()
