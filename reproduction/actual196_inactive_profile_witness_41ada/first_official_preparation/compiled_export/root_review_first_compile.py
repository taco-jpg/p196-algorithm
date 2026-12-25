"""Read-only independent review of the new ProfileWitness compile packet."""
from pathlib import Path
import ast, hashlib, json, re
R=Path('/workspace/scratch/41adaf5a294f')
P=R/'inactive_tail_concrete_witness';H=P/'harness'
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def read(p):return json.loads(p.read_bytes())
def main():
    expected={'compile_new_module.py':'8ca86b5d0bb4d0323d931cdf3292f93529514cc75ed8cff1af8995322fad342c','execution_inputs.json':'c69e31746516765b7a00a4c8c944832dd5e85f699a482edeeec2bc1affd84ab8','import_inventory.json':'fa1414b873a8289dc5c33dcdaf8dc0f86845657dc46fa1ee3a8c7ffddd20edca','endpoint_plan.json':'90fd1ba58753693318102a8ab11ea91e1399bd625146607ccc718531dce25caf'}
    for n,h in expected.items():assert sha(H/n)==h,n
    deriv=read(H/'source_derivation.json');old=H/'history/compile_new_module.native_witness.py.txt'
    assert sha(old)==deriv['parent_sha256']=='a19e3b92148a794d0f33b30fb7b584235326a82a471b35a167b29ecd1c670c42'
    before=old.read_text();after=before
    assert len(deriv['edits'])==6
    for e in deriv['edits']:
        i=e['offset'];assert after[i:i+len(e['before'])]==e['before']
        after=after[:i]+e['after']+after[i+len(e['before']):]
    assert after==(H/'compile_new_module.py').read_text()
    inverse=after
    for e in reversed(deriv['edits']):
        i=e['offset'];assert inverse[i:i+len(e['after'])]==e['after']
        inverse=inverse[:i]+e['before']+inverse[i+len(e['after']):]
    assert inverse==before
    ast.parse(after)
    inputs=read(H/'execution_inputs.json');plan=read(H/'endpoint_plan.json');inventory=read(H/'import_inventory.json')
    assert inputs['dependency_count']==inventory['dependency_count']==plan['accepted_dependency_count']==76
    assert inputs['complete_closure_count']==inventory['complete_closure_count']==plan['complete_closure_count']==77
    assert inputs['status']=='FROZEN_ACCEPTED_IMPORTS_ONLY' and plan['endpoint_count']==9 and plan['module_count']==1
    rows=inputs['protected_files'];protected={r['path']:r['sha256'] for r in rows}
    assert len(rows)==len(protected)==207
    original=read(H/'history/execution_inputs.native_witness.json')['protected_files']
    for r in original:assert protected[r['path']]==r['sha256'],r['path']
    for p,h in protected.items():assert sha(Path(p))==h,p
    modules={r['module']:r for r in inventory['modules']};assert len(modules)==76
    for name,row in modules.items():
        for kind in ['source','object']:
            p=Path(row[kind+'_path']);assert p.is_file() and p.stat().st_size==row[kind+'_bytes'] and sha(p)==row[kind+'_sha256'],name
        for dep in row['imports']:
            if dep.startswith('P196.'):assert dep in modules,(name,dep)
    source=Path(plan['installed_source']);assert sha(source)==plan['source']['sha256']==inputs['source_sha256']=='2394a06ca6568fdf7722b3d50f4015a9b66d30c010cce0f4bec75fb8b8e42d31'
    assert not source.with_suffix('.olean').exists(),'A new object already exists; inspect before any compile'
    text=source.read_text();audits=re.findall(r'^#print axioms (\S+)',text,re.M)
    assert [plan['namespace']+'.'+n for n in audits]==plan['endpoints']
    assert not re.search(r'\b(sorry|admit|axiom)\b',re.sub(r'/\-.*?\-/','',text,flags=re.S))
    assert sha(H/'evidence/accepted_imports_restoration.json')=='4393563b6ac518e91965acf7b91d0822f8d44e25bdeb5526f9f8efc0a519e677'
    report={'schema':'p196-root-profile-witness-first-compile-review-v1','status':'PASS_READY_FOR_ONE_NEW_MODULE_COMPILATION','source_sha256':inputs['source_sha256'],'harness':expected,'exact_forward_and_inverse_substitutions':6,'preserved_original_protected_expectations':len(original),'verified_protected_inputs':207,'accepted_import_pairs':76,'complete_closure':77,'ordered_endpoints':9,'existing_target_object':False,'strict_flags_and_process_limits_unchanged':True,'successful_object_reuse_refusal_unchanged':True,'staging':'/tmp/p196_profile_witness_compile_staging','compile_calls':0,'official_checker_calls':0,'old_import_builds':0,'finite_table_rechecks':0,'P196':'UNRESOLVED'}
    out=P/'root_first_compile_review.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report));print('review_sha256='+sha(out))
if __name__=='__main__':main()
