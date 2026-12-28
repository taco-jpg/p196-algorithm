from pathlib import Path
import json,hashlib,os,errno,copy

ROOT=Path('/workspace/scratch/audit-five-rows49-mod-normalization-retry-native-0001')
BASE=Path('/workspace/scratch/audit-seventeen-one-return40-five-rows49-first-native-0001')
REPAIR=Path('/workspace/scratch/audit-five-rows49-mod-normalization-source-0001')
MODULE='SeventeenOneU26OneReturn40FiveRows49'
records=[]
def check(n,v):
    records.append(dict(name=n,pass_=bool(v)))
    assert v,n
def pin(p):
    p=Path(p);n=p.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):h.update(b);g.update(b)
    return dict(bytes=n,sha256=h.hexdigest(),git_blob_sha1=g.hexdigest(),mode='100644')
def put(n,s):
    p=ROOT/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
def js(n,v):put(n,json.dumps(v,indent=2)+'\n')
def copy_exact(src,n):
    dst=ROOT/n;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(Path(src).read_bytes());assert pin(dst)==pin(src)
old=json.loads((BASE/'INPUT_BINDINGS.json').read_text());run=json.loads((BASE/'LEAN_VERIFICATION.json').read_text());pub=json.loads((REPAIR/'PUBLICATION_COMPLETE.json').read_text())
check('failed_base_closed_once',run['status']=='FAILED' and len(run['stages'])==1 and run['native_processes_started']==1 and run['stages'][0]['object'] is None)
check('exact_total',run['all_column50_seconds']=='626.9355831249926')
check('repair_immutable_pair',pub['candidate']['commit']=='d7b77f8d0a84453aafc9350f3d8caec39c1e9f1a' and pub['readback']['commit']=='0e5bdd4fb576018c68fc3cae6c0e7a714d3c501c')
inputs=copy.deepcopy(old);inputs.update(status='DISABLED_EXACT_TWO_SITE_RETRY',source_commit=pub['candidate']['commit'],source_readback=pub['readback']['commit'],source_root=pub['candidate']['root'])
for key,row in inputs['sources'].items():
    src=REPAIR/'packet'/row['relative_path'];copy_exact(src,'source/'+row['relative_path']);q=ROOT/'source'/row['relative_path'];q.chmod(0o444)
    row.update(path=str(q),binding=pin(q),permissions=0o444)
check('current_source_pin',inputs['sources']['source']['binding']==pub['source'])
check('unchanged_full_audit',inputs['sources']['audit']['binding']==old['sources']['audit']['binding'])
for row in inputs['objects']:
    original=Path(row['path']);dest=ROOT/'objects'/(row['module'].replace('.','/')+'.olean');dest.parent.mkdir(parents=True,exist_ok=True)
    try:os.link(original,dest);mode='hardlink'
    except OSError as e:
        if e.errno!=errno.EXDEV:raise
        import shutil
        shutil.copy2(original,dest);mode='EXDEV_byte_copy'
    check('object_exact_'+row['module'],pin(dest)==row['binding'] and dest.stat().st_mode&0o777==row['permissions'])
    row.update(path=str(dest),parent_overlay_path=str(original),restoration=mode)
check('same94objects',len(inputs['objects'])==94 and [(x['module'],x['binding'],x['receipt_origins']) for x in inputs['objects']]==[(x['module'],x['binding'],x['receipt_origins']) for x in old['objects']])
check('same1476runtime_map',inputs['runtime_and_standard']==old['runtime_and_standard'] and len(inputs['runtime_and_standard'])==1476)
inputs['search_path']['LEAN_PATH']=str(ROOT/'objects')+':'+str(Path(inputs['runtime_root'])/'lean4/lib/lean')
check('same_environment_except_owned_lean_path',all(inputs['search_path'][k]==v for k,v in old['search_path'].items() if k!='LEAN_PATH'))
check('target_absent',not (ROOT/'objects'/(MODULE+'.olean')).exists())
before=(BASE/'verify_three_stages.py').read_text();ops=[dict(name='current_source',before="==inputs['source_commit']=='d00b80709804ddf1d7ca45959fca5299459dce95'",after="==inputs['source_commit']=='d7b77f8d0a84453aafc9350f3d8caec39c1e9f1a'"),dict(name='preserved_failed_charge',before="assert prior==Decimal('612.2148865589926')",after="assert prior==Decimal('626.9355831249926')")]
after=before
for op in ops:
    check(op['name']+'_unique_before',after.count(op['before'])==1);after=after.replace(op['before'],op['after'],1);check(op['name']+'_unique_after',after.count(op['after'])==1)
inv=after
for op in reversed(ops):inv=inv.replace(op['after'],op['before'],1)
check('whole_runner_inverse',inv==before)
put('verify_three_stages.py',after);js('INPUT_BINDINGS.json',inputs)
copy_exact(BASE/'verify_three_stages.py','reference/BEFORE_RUNNER.py');copy_exact(BASE/'INPUT_BINDINGS.json','reference/BEFORE_INPUT_BINDINGS.json')
js('RUNNER_DELTA.json',dict(schema=1,baseline_failure='183a00d443e5d0da5b6274808b35ca673a0170ec',before=pin(BASE/'verify_three_stages.py'),after=pin(ROOT/'verify_three_stages.py'),operations=ops,whole_inverse=True,stage_logic_unchanged=True,limits_unchanged=True,fence_unchanged=True))
history=dict(schema=1,prior_consumed_seconds='626.9355831249926',cost_reset=False,prior_failure=json.loads((BASE/'FAILURE_PUBLICATION_COMPLETE.json').read_text()),prior_history=pin(BASE/'PRIOR_ATTEMPT_HISTORY.json'),new_consumed_sequence=pin(BASE/'LEAN_VERIFICATION.json'),new_sequence_charge_seconds='14.720696566',prior_before_sequence='612.2148865589926',native_processes_this_preparation=0)
js('PRIOR_ATTEMPT_HISTORY.json',history)
for n in ['PRIOR_ATTEMPT_HISTORY.json','LEAN_VERIFICATION.json','01_compile.log','01_compile.resource.json','FAILURE_PUBLICATION_COMPLETE.json','PRELAUNCH_AUTHORITY.json']:copy_exact(BASE/n,'history/'+n)
for p in sorted((REPAIR/'packet').rglob('*')):
    if p.is_file():copy_exact(p,'source_candidate/'+p.relative_to(REPAIR/'packet').as_posix())
copy_exact(REPAIR/'PUBLICATION_COMPLETE.json','source_candidate/PUBLICATION_COMPLETE.json');copy_exact(REPAIR/'readback/SOURCE_READBACK.json','source_candidate/SOURCE_READBACK.json')
claim=json.loads((BASE/'PRELAUNCH_AUTHORITY.json').read_text())['task'];js('ACTUAL_NATIVE_CLAIM.json',claim)
limits=json.loads((BASE/'PRELAUNCH_AUTHORITY.json').read_text())['limits']
js('DISABLED_AUTHORITY.json',dict(schema=1,native_enabled=False,root_review_complete=False,status='FROZEN_PREPARATION_SNAPSHOT_ONLY_NOT_RETRY_GRANT',agent=468,fence=3,task=claim,source_commit=pub['candidate']['commit'],source_readback=pub['readback']['commit'],new_processes_allowed=3,limits=limits,prior_consumed_seconds='626.9355831249926',current_genuine_source_review=None,fresh_root_authority_required=True))
js('CURRENT_DEPENDENCY_RESOLUTION.json',dict(schema=1,source=pub['candidate'],source_readback=pub['readback'],source_only=True,current_review_pending=True,baseline_failure=history['prior_failure'],checked_parent='2217fd6cefb44d4a8bfdce9a6ab2eb4482fcf409',objects=94,saved_receipt_rows=sum(len(x['receipt_origins']) for x in inputs['objects']),all94_original_modules_objects_receipts_preserved=True,runtime1476_map_exact=True,historical_three_twelve_data_completion_and_lf_qualifications_retained=True,new_native_processes=0))
js('PREPARATION_SCOPE.json',dict(schema=1,status='DISABLED_RETRY_PREPARATION',native_processes=0,source_native_retries=0,runner_inverse_groups=2,prior_column50_seconds='626.9355831249926',source_changes='Only the frozen two-site source correction; full audit and actual consumer proof remain exact.',objects_restored_without_native=94,old149_or35_or121_suite_reruns=0,root_review_and_fresh_grant_pending=True,P196='UNDECIDED'))
js('PREPARATION_DATA_REPORT.json',dict(schema=1,status='PASS_DISABLED',records=records,passed=len(records),failed=0,native_processes=0,old_suites_rerun=0))
rows=[dict(path=p.relative_to(ROOT).as_posix(),**pin(p)) for p in sorted(ROOT.rglob('*')) if p.is_file() and 'objects' not in p.relative_to(ROOT).parts]
js('PREPARATION_PACKET_MANIFEST.json',dict(schema=1,files=rows,self_excluded=True,native_processes=0))
files={r['path']:(ROOT/r['path']).read_text() for r in rows};files['PREPARATION_PACKET_MANIFEST.json']=(ROOT/'PREPARATION_PACKET_MANIFEST.json').read_text();(ROOT/'PUBLICATION_EXPORT.json').write_text(json.dumps(files,ensure_ascii=False,separators=(',',':')))
print(json.dumps(dict(status='PASS_DISABLED',records=len(records),files=len(files),runner=pin(ROOT/'verify_three_stages.py'),inputs=pin(ROOT/'INPUT_BINDINGS.json'),objects=94,receipt_rows=sum(len(x['receipt_origins']) for x in inputs['objects']),native_processes=0)))
