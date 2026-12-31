#!/usr/bin/env python3
"""Root-only335 continuation: one full5/no-predicate target, exact125 providers, unchanged four gates."""
from pathlib import Path
import fcntl,hashlib,importlib.util,json,os,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent.parent
manifest_path=W/'controls/manifest.json'
assert len(sys.argv)==2 and hashlib.sha256(manifest_path.read_bytes()).hexdigest()==sys.argv[1],'exact manifest SHA256 argument required'
manifest=json.loads(manifest_path.read_bytes())
for entry in manifest['files']:
    q=W/entry['relative_path'];b=q.read_bytes()
    assert len(b)==entry['bytes'] and hashlib.sha256(b).hexdigest()==entry['sha256']
from common import C,P,R,RT,L,K,U,NAMES,authority,check_inputs,target_paths,pin,sha,relative,need
authority()
runtime_ready=json.loads((W/'input/runtime_readiness.json').read_bytes())
assert runtime_ready['status']=='EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION'
assert runtime_ready['manifest_sha256']==C['runtime_manifest']['sha256']
assert runtime_ready['compiler_sha256']==C['runtime']['compiler_sha256']
assert runtime_ready['checker_sha256']==C['runtime']['checker_sha256']
lock_path=W.parent/'native_lane.lock'
global_lock=lock_path.open('a');fcntl.flock(global_lock,fcntl.LOCK_EX)
check_inputs()
ap=R/'accepted.json'
assert not ap.exists() and not (R/'attempts').exists(),'new fixed scope refuses an existing attempt or acceptance registry'
s=importlib.util.spec_from_file_location('unchanged_reference_gate_utility',U)
u=importlib.util.module_from_spec(s);s.loader.exec_module(u)
assert u.ALLOWED_AXIOMS==set(C['allowed_axioms'])
env=dict(os.environ)
for key in list(env):
    if key.startswith(('GIT_','GITHUB_','ACTIONS_')) or key in ('GH_TOKEN','PYTHONPATH','PYTHONHOME','LEAN_PATH','LEAN_SYSROOT'):env.pop(key,None)
env.update(LEAN_NUM_THREADS='1',LEAN_PATH=str(R/'lib'),LEAN_SYSROOT=str(L.parent.parent),PYTHONNOUSERSITE='1',PYTHONDONTWRITEBYTECODE='1',ELAN_TOOLCHAIN=C['runtime']['toolchain'])
env['PATH']=str(L.parent)+':'+env.get('PATH','')
frozen={W/e['relative_path']:e['sha256'] for e in manifest['files']}
frozen[manifest_path]=sys.argv[1]
completed=[]
completed_evidence={}
def verify_completed():
    if not completed:
        assert not ap.exists();return
    accepted=json.loads(ap.read_bytes());assert set(accepted)==set(completed)
    for path,wanted in completed_evidence.items():assert sha(path)==wanted,('completed evidence changed',str(path))
    for n in completed:
        i=NAMES.index(n);t=C['targets'][i];e=accepted[n]
        source,audit=target_paths(t);outcome=Path(e['outcome'])
        q=json.loads(outcome.read_bytes())
        assert q['status']=='SCOPED_RESEARCH_ACCEPTANCE' and q['all_actions']==4 and q['module']==n
        assert q['source']==e['source']==pin(source) and q['audit']==e['audit']==pin(audit)
        assert q['object']==e['object']==pin(R/relative(n,'object'))
        assert q['axioms']==e['axioms'] and q['control_manifest']['sha256']==sys.argv[1]
        assert [a['name'] for a in q['actions']]==['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit']
        for a in q['actions']:
            assert a['status']=='passed' and a['exit_code']==0 and not a['wall_timeout']
            assert a['cpu_limit_seconds']==a['wall_limit_seconds']==1200 and a['address_space_limit_bytes']==8589934592 and a['LEAN_NUM_THREADS']=='1'
            assert sha(a['log'])==a['log_sha256']
            assert json.loads((outcome.parent/(a['name']+'.json')).read_bytes())==a
        for action_index in (0,2,3):
            assert u.audit_axioms(Path(q['actions'][action_index]['log']).read_text(),t['endpoints'])==q['axioms']
def run_target(index):
    t=C['targets'][index];full=t['module'];module=full.rsplit('.',1)[1]
    assert tuple(completed)==NAMES[:index]
    verify_completed();check_inputs(completed)
    source,audit=target_paths(t);src=source.read_bytes();aud=audit.read_bytes()
    endpoints=re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',aud.decode(),re.M)
    endpoint_namespace='Direct196Overflow.'+module
    endpoints=[e if e.startswith('Direct196Overflow.') else endpoint_namespace+'.'+e for e in endpoints]
    assert endpoints==t['endpoints']
    srcpath=R/relative(full,'source');obj=R/relative(full,'object')
    assert not obj.exists()
    O=R/'attempts'/module/'attempt01';O.mkdir(parents=True,exist_ok=False)
    (O/'selected_source.lean').write_bytes(src);(O/'selected_audit.lean').write_bytes(aud)
    providers={n:dict(local_object=pin(R/relative(n,'object'))) for n in list(P['providers'])+completed}
    prior_acceptances={n:json.loads(ap.read_bytes())[n] for n in completed}
    receipt=dict(schema='p196.three-three-five-portable-native.v1',status='RUNNING',module=full,runtime=C['runtime'],
      source=pin(source),audit=pin(audit),imports=t['imports'],endpoints=endpoints,source_endpoints=t['source_endpoints'],
      contract=pin(W/'controls/config.json'),input_closure=pin(W/'input/providers.json'),
      control_manifest=pin(manifest_path),runner=pin(Path(__file__)),runtime_readiness=pin(W/'input/runtime_readiness.json'),
      restoration=pin(R/'restoration.json'),inherited_provider_count=124,retained_native_provider_count=1,active_provider_count=125+index,historical_qualifications=C['historical_boundaries'],
      retained_provider_acceptances=C['retained_acceptances'],retained_provider_reference_root=str(W),inherited_retained_acceptances=C['inherited_retained_acceptances'],inherited_retained_reference_root=C['inherited_retained_reference_root'],
      earlier_target_acceptances=prior_acceptances,full_theorem_assertions=t['full_theorem_assertions'],axiom_endpoint_count=len(endpoints),theorem_endpoints=t['theorem_endpoints'],definition_endpoints=t['definition_endpoints'],definition_signatures=t['definition_signatures'],
      credit_classification=t['credit_classification'],actions=[],
      original_full7_all335_attestation='UNCHANGED_NOT_SATISFIED_OR_REPLACED',original_full493_context='UNCHANGED_NOT_REPLACED',
      broader_integration='PENDING',accepted_dependency_compilation=False,accepted_dependency_replay=False,
      old_intake_actions=0,p196_status='UNDECIDED',native_lock=str(lock_path))
    def save():u.atomic(O/'outcome.json',receipt)
    def action(name,args):
        for path,wanted in frozen.items():assert sha(path)==wanted,('frozen input changed',str(path))
        assert srcpath.read_bytes()==src and source.read_bytes()==src and audit.read_bytes()==aud
        verify_completed();check_inputs(completed,full)
        a=u.run(name,args,O,env,R/'sources',wall=1200)
        receipt['actions'].append(a);save();assert a['status']=='passed',(name,a['log'])
        return Path(a['log']).read_text()
    save()
    try:
     text=action('strict-build',[str(L),'-j1','-DwarningAsError=true','-o',str(obj),str(srcpath)])
     receipt['axioms']=u.audit_axioms(text,endpoints);receipt['object']=pin(obj);save()
     action('official-same-object-replay',[str(K),full])
     simple=O/'ImportedAudit.lean';simple.write_text('import '+full+'\n'+''.join('#print axioms '+e+'\n' for e in endpoints))
     assert u.audit_axioms(action('imported-axiom-audit',[str(L),'-j1','-DwarningAsError=true',str(simple)]),endpoints)==receipt['axioms']
     assert u.audit_axioms(action('full-type-audit',[str(L),'-j1','-DwarningAsError=true',str(O/'selected_audit.lean')]),endpoints)==receipt['axioms']
     assert pin(obj)==receipt['object']
     for e in providers.values():assert pin(Path(e['local_object']['path']))==e['local_object']
     receipt.update(status='SCOPED_RESEARCH_ACCEPTANCE',full_theorem_assertions=t['full_theorem_assertions'],all_actions=4,completed_utc=u.utc())
     with (R/'accepted_fresh.lock').open('a') as lock:
      fcntl.flock(lock,fcntl.LOCK_EX);accepted=json.loads(ap.read_text()) if ap.exists() else {};assert full not in accepted
      accepted[full]={'source':receipt['source'],'audit':receipt['audit'],'object':receipt['object'],'outcome':str(O/'outcome.json'),'full_theorem_assertions':t['full_theorem_assertions'],'definition_signatures':t['definition_signatures'],'axiom_endpoint_count':len(endpoints),'axioms':receipt['axioms']};u.atomic(ap,accepted)
    except BaseException as e:
     receipt.update(status='FAILED_PRESERVED',error=repr(e),completed_utc=u.utc());save();raise
    save();print(json.dumps({'module':full,'status':receipt['status'],'outcome':str(O/'outcome.json'),'object':receipt['object'],'full_theorem_assertions':t['full_theorem_assertions'],'definition_signatures':t['definition_signatures'],'axiom_endpoint_count':len(endpoints)},sort_keys=True))

for index in range(1):
    run_target(index)
    completed.append(NAMES[index])
    outcome=R/'attempts'/NAMES[index].rsplit('.',1)[1]/'attempt01'
    for path in outcome.iterdir():
        if path.is_file():completed_evidence[path]=sha(path)
    completed_evidence[R/relative(NAMES[index],'object')]=sha(R/relative(NAMES[index],'object'))
    verify_completed();check_inputs(completed)
u.atomic(R/'completion.json',dict(status='SCOPED_RESEARCH_ACCEPTANCE',targets=completed,full_theorem_assertions=5,definition_signatures=0,definition_body_assertions=0,axiom_endpoint_count=5,successful_proof_actions=4,accepted_registry=pin(ap),control_manifest=pin(manifest_path),accepted_dependency_compilations=0,accepted_dependency_replays=0,original_full7_all335='UNCHANGED_NOT_REPLACED',original_full493='UNCHANGED_NOT_REPLACED',p196_status='UNDECIDED'))
