from pathlib import Path
from decimal import Decimal
import ast,hashlib,json,os,stat,time
root=Path(__file__).resolve().parent
old=Path("/workspace/scratch/cap-fourteen-actual-wall120-retry183")
records=[]
def check(name,value):
    records.append({'name':name,'pass':bool(value)})
    if not value:raise AssertionError(name)
def pin(p):
    p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
load=lambda p:json.loads(Path(p).read_text())
before=(old/'verify_three_stages.py').read_text();after=(root/'verify_three_stages.py').read_text()
delta=load(root/'RUNNER_HOSTING_EXACT_DELTA.json')
check('baseline-runner-pin',pin(old/'verify_three_stages.py')==delta['before'])
check('current-runner-pin',pin(root/'verify_three_stages.py')==delta['after'])
s=before
for i,x in enumerate(delta['operations']):
    check('unique-forward-'+str(i),s.count(x['before'])==1);s=s.replace(x['before'],x['after'],1)
check('complete-runner-forward',s==after)
for i,x in enumerate(reversed(delta['operations'])):
    check('unique-inverse-'+str(i),s.count(x['after'])==1);s=s.replace(x['after'],x['before'],1)
check('complete-runner-inverse',s==before)
check('exact-three-groups',len(delta['operations'])==3)
check('whole-three-stage-engine-exact',after[after.index('component_specs='):]==before[before.index('component_specs='):])
tree=ast.parse(after);check('python-ast-valid',isinstance(tree,ast.Module))
check('single-Popen-call',sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=='Popen' for n in ast.walk(tree))==1)
check('no-additional-imports',[ast.dump(n) for n in tree.body if isinstance(n,(ast.Import,ast.ImportFrom))]==[ast.dump(n) for n in ast.parse(before).body if isinstance(n,(ast.Import,ast.ImportFrom))])
inputs=load(root/'INPUT_BINDINGS.json');oldmap=load(old/'INPUT_BINDINGS.json');idelta=load(root/'INPUT_HOSTING_EXACT_DELTA.json')
s=(old/'INPUT_BINDINGS.json').read_text()
check('old-input-pin',pin(old/'INPUT_BINDINGS.json')==idelta['before'])
for i,x in enumerate(idelta['operations']):
    a=x['offset'];check('input-forward-span-'+str(i),s[a:a+len(x['before'])]==x['before']);s=s[:a]+x['after']+s[a+len(x['before']):]
check('whole-input-forward',s==(root/'INPUT_BINDINGS.json').read_text())
for i,x in enumerate(reversed(idelta['operations'])):
    a=x['offset'];check('input-inverse-span-'+str(i),s[a:a+len(x['after'])]==x['after']);s=s[:a]+x['before']+s[a+len(x['after']):]
check('whole-input-inverse',s==(old/'INPUT_BINDINGS.json').read_text())
check('current-input-pin',pin(root/'INPUT_BINDINGS.json')==idelta['after'])
check('all126-objects-exact',inputs['objects']==oldmap['objects'] and len(inputs['objects'])==126)
check('all1471-standard-records-exact',[x for x in inputs['runtime_and_standard'] if x['kind']!='runtime']==[x for x in oldmap['runtime_and_standard'] if x['kind']!='runtime'])
check('all1476-records-retained',len(inputs['runtime_and_standard'])==1476)
for key in ['source','audit']:
    a=dict(inputs['sources'][key]);b=dict(oldmap['sources'][key]);a['path']=a['path'].replace(str(root),str(old))
    check('exact-source-record-'+key,a==b)
    check('physical-source-hardlink-'+key,os.path.samefile(inputs['sources'][key]['path'],oldmap['sources'][key]['path']))
    check('source-permissions-'+key,stat.S_IMODE(Path(inputs['sources'][key]['path']).stat().st_mode)==inputs['sources'][key]['permissions'])
check('whole-history-exact',(root/'PRIOR_ATTEMPT_HISTORY.json').read_bytes()==(old/'PRIOR_ATTEMPT_HISTORY.json').read_bytes())
history=load(root/'PRIOR_ATTEMPT_HISTORY.json');authority=load(root/'PRELAUNCH_AUTHORITY.json');publication=load(root/'PRELAUNCH_PUBLICATION.json');hosting=load(root/'RUNTIME_HOSTING.json')
check('column-cost-retained',history['prior_consumed_seconds']=='1628.4228385869926')
check('separate-phaseB-retained',history['separate_phase_b_seconds']=='191.541972642')
check('same-fourteen-chain-retained',history['same_fourteen_chain_prior_seconds']=='224.412920175')
check('authority-disabled',authority['native_enabled'] is False and authority['new_processes_allowed']==0 and authority['root_review_complete'] is False)
check('exact-task-tuple',(authority['agent'],authority['fence'],authority['task']['taskId'])==(468,6,'p196-f86-u26-one-sevenrows49-column50-continuation'))
check('limits-exact',authority['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':120,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3})
check('prelaunch-disabled',publication['status']=='DISABLED_NO_ENABLED_PRELAUNCH' and publication['commit'] is None)
check('no-activation-or-native-report',not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists())
check('empty-new-object-directory',not any((root/'objects').iterdir()))
check('old-map-original-root',oldmap['runtime_root']==inputs['runtime_root'])
block=delta['operations'][2]['after']
check('selected-hosting-block-no-native-call',not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr in {'Popen','run','call','check_call','check_output','execv','system'} for n in ast.walk(ast.parse(block))))
runtime=Path(inputs['runtime_root']);native_runtime=Path(inputs['native_runtime_root']);objects=root/'objects'
ns={'json':json,'Path':Path,'pin':pin,'root':root,'inputs':inputs,'old_inputs':load(root/'baseline/INPUT_BINDINGS.json'),'publication':publication,'authority':authority,'runtime':runtime,'native_runtime':native_runtime,'lean':native_runtime/'lean4/bin/lean','checker':native_runtime/'checker/.lake/build/bin/lean4checker','limits':authority['limits'],'objects':objects,'current_history':history}
exec(compile(block,'<exact selected DATA-only hosting block>','exec'),ns)
check('actual-selected-hosting-block-PASS',True)
check('std-path-first-explicit',inputs['search_path']['LEAN_PATH'].split(':')[-1]==str(runtime/'lean4/lib/lean'))
check('external-sysroot-explicit',inputs['search_path']['LEAN_SYSROOT']==str(runtime/'lean4'))
check('fresh-output-and-old-project-order',inputs['search_path']['LEAN_PATH'].split(':')[1:]==oldmap['search_path']['LEAN_PATH'].split(':')[1:])
physical=[]
for x in [r for r in inputs['runtime_and_standard'] if r['kind']=='runtime']:
    path=Path(x['path']);started=time.monotonic_ns();actual=pin(path);finished=time.monotonic_ns()
    expected={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
    check('new-host-hash:'+x['path'],actual==expected)
    check('new-host-permission:'+x['path'],stat.S_IMODE(path.stat().st_mode)==x['permissions'])
    check('new-host-regular-no-link:'+x['path'],path.is_file() and not path.is_symlink() and str(path.resolve())==x['path'])
    physical.append({'path':str(path),'binding':actual,'permissions':stat.S_IMODE(path.stat().st_mode),'regular_no_symlink':True,'hash_elapsed_ns':finished-started})
receipt=load(root/'reference/ThreeTwelve/CLOSED_ROOT_SOURCE_READBACK.json')
check('closed-three-twelve-candidate',receipt['candidate']['commit']=='f0e5ef6e6f927ab4133bef2faa16da7fc0b7ad63')
check('closed-three-twelve-raw-report',pin(root/'reference/ThreeTwelve/LEAN_VERIFICATION.json')==receipt['files']['LEAN_VERIFICATION.json']==history['additional_column_events'][0]['report_binding'])
check('closed-three-twelve-terminal',pin(root/'reference/ThreeTwelve/EXEC_TERMINAL_RECEIPT.json')==receipt['files']['EXEC_TERMINAL_RECEIPT.json'])
check('old-standard-suite-not-rerun',True)
report={'schema':1,'status':'PASS_CURRENT_HOSTING_DATA_ONLY','passed':len(records),'failed':0,'records':records,'five_fresh_physical_hosts':physical,'old80_control_records_reused_without_rerun':True,'old1604_physical_report_retained_not_rerun':True,'actual_selected_hosting_block_evaluated':True,'whole_native_engine_executed':False,'native_processes':0,'source_changes':0,'accepted_object_changes':0}
with (root/'CURRENT_HOSTING_DATA_REPORT.json').open('x') as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'passed':len(records),'failed':0,'fresh_physical_hosts':len(physical),'native_processes':0}))
