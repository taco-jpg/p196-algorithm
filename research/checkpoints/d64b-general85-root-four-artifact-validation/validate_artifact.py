#!/usr/bin/env python3
"""Validate actual canonical CI delivery; no Lean or construction query."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, json, stat, zipfile
HERE=Path(__file__).resolve().parent
PAYLOAD=HERE.parents[2]
CONTROL=PAYLOAD/'research/checkpoints/d64b-general85-root-four'
MANIFEST_SHA='9e2ea488e8c1d5ca49265d51e305cbcbd1fc62693040e72682e35832b08c87ca'
BASE='7adbac8898c9cfdf4c927b0a8388d69e51bd629f'
BRANCH='research/d64b-general85-phase53-head-lower'
ALLOWED={'propext','Classical.choice','Quot.sound'}
EXPECTED_ENDPOINTS=["N228ClosingPrefix85.phase52_prefix95_source","N228ClosingPrefix85.phases52_53_head10_forces18","N228ClosingPrefix85.first228_phase54_head10_forces18","N228ClosingPrefix85.phase54_head_ge_nine_second_bound","N228ClosingPrefix85.phases54_55_even_head_second_bound","N228ClosingPrefix85.first228_phase56_even_head_second_bound","N228ClosingPrefix85.first228_phase56_no_prefix1016_or1217","N228ClosingPrefix85.phase54_source_head_ge_ten_second_le_head","N228ClosingPrefix85.phases52_to55_even_head_second_le_head","N228ClosingPrefix85.first228_phase56_even_head_second_le_head","N228ClosingPrefix85.first228_phase56_no_prefix1012","N228ClosingPrefix85.phase54_source_head_ge_ten_preserved","N228ClosingPrefix85.phase54_prefix1018_target","N228ClosingPrefix85.phases52_to55_no_head_one","N228ClosingPrefix85.first228_phase56_no_head_one","N228ClosingPrefix85.phase54_prefix15_second_le_sixteen","N228ClosingPrefix85.phase55_prefix1218_source","N228ClosingPrefix85.phases54_55_no_prefix1218","N228ClosingPrefix85.first228_phase56_no_prefix1218","N228ClosingPrefix85.phase54_prefix118_third_le_sixteen","N228ClosingPrefix85.phase55_prefix31816_source","N228ClosingPrefix85.phases54_55_no_prefix31816","N228ClosingPrefix85.first228_phase56_no_prefix31816"]
EXPECTED_FINALS=["N228ClosingPrefix85.first228_phase56_no_prefix1218","N228ClosingPrefix85.first228_phase56_no_prefix31816","N228ClosingPrefix85.first228_phase54_head10_forces18","N228ClosingPrefix85.first228_phase56_even_head_second_bound","N228ClosingPrefix85.first228_phase56_no_prefix1016_or1217","N228ClosingPrefix85.first228_phase56_even_head_second_le_head","N228ClosingPrefix85.first228_phase56_no_prefix1012","N228ClosingPrefix85.first228_phase56_no_head_one"]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
def binding(p):
    p=Path(p);return {'path':str(p.resolve()),'sha256':sha(p),'bytes':p.stat().st_size}
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()

def main():
    ap=argparse.ArgumentParser()
    for name in ['artifact-dir','archive','delivery','output']:
        ap.add_argument('--'+name,type=Path,required=True)
    ap.add_argument('--commit',required=True)
    for name in ['run-id','run-attempt','job-id','artifact-id']:
        ap.add_argument('--'+name,type=int,required=True)
    a=ap.parse_args();ART=a.artifact_dir.resolve();mp=CONTROL/'manifest.json'
    assert sha(mp)==MANIFEST_SHA
    m=read(mp);delivery=read(a.delivery);run=delivery['run'];commit=delivery['commit']
    assert commit['sha']==a.commit and [x['sha'] for x in commit['parents']]==['a202464f6b8c6adf703f0b79112c7eceb58d9f2e']
    assert run['id']==a.run_id and run['run_attempt']==a.run_attempt
    assert run['status']=='completed' and run['conclusion']=='success' and run['event']=='push'
    assert run['head_sha']==a.commit and run['head_branch']==BRANCH
    job=next(x for x in delivery['jobs']['jobs'] if x['id']==a.job_id)
    assert job['run_id']==a.run_id and job['status']=='completed' and job['conclusion']=='success'
    artifact=next(x for x in delivery['artifacts']['artifacts'] if x['id']==a.artifact_id)
    assert not artifact['expired'] and artifact['name']==f'd64b-general85-root-four-{a.run_id}-{a.run_attempt}'
    assert artifact['workflow_run']['head_sha']==a.commit and artifact['workflow_run']['head_branch']==BRANCH
    assert artifact['workflow_run']['id']==a.run_id and artifact['digest']=='sha256:'+sha(a.archive)
    assert artifact['size_in_bytes']==a.archive.stat().st_size
    names=set()
    with zipfile.ZipFile(a.archive) as z:
        for member in z.infolist():
            if member.is_dir():continue
            p=PurePosixPath(member.filename)
            assert not p.is_absolute() and '..' not in p.parts
            assert not stat.S_ISLNK(member.external_attr>>16) and member.filename not in names
            names.add(member.filename)
            assert (ART/Path(*p.parts)).read_bytes()==z.read(member),member.filename
    assert {p.relative_to(ART).as_posix() for p in ART.rglob('*') if p.is_file()}==names
    assert (ART/'control/manifest.json').read_bytes()==mp.read_bytes()
    control=CONTROL
    for p in control.rglob('*'):
        if p.is_file():assert (ART/'control'/p.relative_to(control)).read_bytes()==p.read_bytes()
    workflow=PAYLOAD/'.github/workflows/research-d64b-general85-phase53-head-lower.yml'
    assert sha(workflow)=='4e059eb443936f298bea294cf3f535c2fa9f69e6edcb8f483ade18f18be9e2db'
    workflow_member_present=(ART/'workflow.yml').is_file()
    if workflow_member_present:
        assert (ART/'workflow.yml').read_bytes()==workflow.read_bytes()
    rp=ART/'verification.json';r=read(rp);sp=ART/'source_bound_receipt.json';s=read(sp);p=read(ART/'preflight.json')
    assert s['status']=='VERIFIED_CHANGED_ONLY' and not s['errors']
    assert s['repository']==m['repository']=='taco-jpg/p196-algorithm'
    assert s['source_commit']==r['source_commit']==p['source_commit']==a.commit
    assert s['base_commit']==r['base']==p['base_commit']==m['base_commit']==BASE
    assert s['branch']==p['branch']==m['branch']==BRANCH
    assert s['run_id']==str(a.run_id) and s['run_attempt']==str(a.run_attempt)
    assert s['verification_sha256']==sha(rp)=='2b48f9087225c79b73a111bcaa87daeaea75d3f94d8ae393f260c68fdf7652ba'
    assert sha(sp)=='ca0cda846fee16d1e2e4d316d22628e54fd2a64150b33363a4aadf52f128706e'
    assert s['P196_status']=='UNRESOLVED' and s['main_branch_integration_claimed'] is False
    for k in ['catalog_outcome','preflight_outcome','verification_outcome']:assert s[k]=='success'
    assert (ART/'verification_exit_code.txt').read_text().strip()=='0'
    assert p['status']=='PASS_EXACT_SOURCE_AND_BRANCH_BINDING' and p['manifest_sha256']==MANIFEST_SHA
    assert p['closure_modules']==len(m['modules'])==94 and p['existing_baseline_modules']==89
    assert r['status']=='passed' and r['mode']=='changed' and not r['errors']
    assert r['toolchain']==m['toolchain']=='leanprover/lean4:v4.19.0'
    assert set(r['allowed_axioms'])==set(m['allowed_axioms'])==ALLOWED
    assert r['verification_script_sha256']==m['canonical_verifier_sha256']==sha(ART/'canonical_tools/verify.py')
    for name,expected in m['unchanged_tools_git_blobs'].items():
        assert blob((ART/'canonical_tools'/name).read_bytes())==expected
    for row in s['files']:
        rel=Path(row['path']);assert not rel.is_absolute() and '..' not in rel.parts
        q=ART/rel;assert sha(q)==row['sha256'] and q.stat().st_size==row['bytes']
    for module,row in m['modules'].items():
        q=PAYLOAD/row['path']
        assert sha(q)==r['source_modules_sha256'][module]==row['sha256']
        assert blob(q.read_bytes())==row['git_blob'] and q.stat().st_size==row['bytes']
        if module in m['new_modules']:
            assert (ART/'source'/row['path']).read_bytes()==q.read_bytes()
    new=set(m['new_modules']);assert len(new)==5
    assert new==set(p['new_modules'])==set(r['requested_build_modules'])==set(s['requested_build_modules'])==set(s['module_objects'])
    assert s['phases']==r['phases'] and s['endpoint_audits']==r['endpoint_audits']
    assert set(r['phases'])=={'rules','build','kernel_replay','axioms'}
    for phase in r['phases'].values():assert phase['status']=='passed' and not phase.get('errors',[])
    build=r['phases']['build'];replay=r['phases']['kernel_replay']
    assert build['returncode']==0 and build['selected_module_count']==5
    assert replay['module_count']==5 and replay['incomplete_count']==0
    assert replay['accepted_unchanged_count']==0 and replay['requested_replay_count']==5
    assert set(replay['accepted_module_keys'])==new
    ledger=read(ART/'kernel-replay-ok.json')
    prior_ledger=read(ART/'kernel-replay-before.json');assert isinstance(prior_ledger,dict)
    required_fresh=set(m['required_fresh_modules'])
    assert required_fresh=={"P196.N228ClosingPrefix85.Phase53TenSuccessor","P196.N228ClosingPrefix85.Phase55EvenHeadBound","P196.N228ClosingPrefix85.Phase55EvenHeadDominance","P196.N228ClosingPrefix85.Phase55NoHeadOne"}
    assert sum(row['path']=='kernel-replay-before.json' for row in s['files'])==1
    for module in required_fresh:
        assert prior_ledger.get(module)!=replay['accepted_module_keys'][module]
        assert ledger[module]==replay['accepted_module_keys'][module]
    fresh_modules={module for module in new if prior_ledger.get(module)!=replay['accepted_module_keys'][module]}
    unchanged_modules=new-fresh_modules
    assert required_fresh<=fresh_modules and len(unchanged_modules)==0
    assert len(fresh_modules)==replay['requested_replay_count']
    assert len(unchanged_modules)==replay['accepted_unchanged_count']
    modules={}
    for module in sorted(new):
        row=m['modules'][module];q=ART/'source'/row['path'];tp=ART/'lake_traces'/(module+'.trace')
        trace=read(tp);assert not any(x.get('level')=='error' for x in trace['log'])
        objects=s['module_objects'][module]
        assert objects['.olean']['bytes']>0 and len(objects['.olean']['sha256'])==64
        assert sha(tp)==objects['.trace']['sha256']
        key=replay['accepted_module_keys'][module];assert ledger[module]==key
        modules[module]={'source':binding(q),'source_sha256':row['sha256'],
          'build_evidence':{'kind':'canonical_successful_selected_module_build','phase':build},
          'replay_evidence':{'kind':'canonical_official_lean4checker_acceptance','accepted_module_key':key,
            'fresh_for_all_selected_modules':replay['accepted_unchanged_count']==0,
            'fresh_for_module':module in fresh_modules,'accepted_unchanged_for_module':module in unchanged_modules},
          'lake_trace':binding(tp),'remote_object_identity':objects,'local_olean_bytes_present':False}
    projects={};endpoints={}
    for path,row in m['registry_fragments'].items():
        q=ART/'source'/path;assert sha(q)==row['sha256'] and q.read_bytes()==(PAYLOAD/path).read_bytes()
        e=row['entry'];audit=r['endpoint_audits'][e['id']]
        assert audit['requested']==e['endpoints']
        assert set(audit['observed_axioms'])==set(e['endpoints'])==set(e['endpoint_modules'])
        for endpoint,axioms in audit['observed_axioms'].items():
            assert set(axioms)<=ALLOWED and e['endpoint_modules'][endpoint] in new and endpoint not in endpoints
            endpoints[endpoint]=e['endpoint_modules'][endpoint]
        projects[e['id']]={'registry':binding(q),'endpoint_modules':e['endpoint_modules'],'audit':audit}
    assert set(projects)==set(r['requested_audit_projects'])==set(r['endpoint_audits'])
    assert len(endpoints)==r['phases']['axioms']['endpoint_entries_checked']==23
    assert set(EXPECTED_ENDPOINTS)==set(endpoints)
    assert m['required_final_endpoints']==EXPECTED_FINALS and set(EXPECTED_FINALS)<=set(endpoints)
    log=(ART/'verification.log').read_text()
    assert '[axioms] 23 endpoints checked' in log and 'ALL CHECKS PASSED (changed files only, against '+BASE+')' in log
    gate={'schema':'p196-canonical-remote-proof-gate-v1','status':'PASS_EXACT_REMOTE_CANONICAL_BUILD_REPLAY_AND_AXIOMS',
      'evidence_kind':'canonical_remote','scope':"Four actual phase52–55 necessary-structure continuations retain full borders, same-word carries, arbitrary finite tails and independent original laps. No whole85, global First228 or existence claim.",
      'repository':s['repository'],'source_commit':a.commit,'base_commit':BASE,'immediate_parent_commit':'a202464f6b8c6adf703f0b79112c7eceb58d9f2e','branch':BRANCH,
      'run_id':a.run_id,'run_attempt':a.run_attempt,'job_id':a.job_id,'artifact_id':a.artifact_id,'run_url':s['run_url'],
      'archive':binding(a.archive),'source_closure_manifest':binding(mp),'source_bound_receipt':binding(sp),
      'canonical_report':binding(rp),'canonical_log':binding(ART/'verification.log'),'preflight':binding(ART/'preflight.json'),
      'pre_replay_ledger':binding(ART/'kernel-replay-before.json'),'required_fresh_modules':m['required_fresh_modules'],
      'required_new_module_prior_keys_differ':True,
      'fresh_selected_modules':sorted(fresh_modules),'accepted_unchanged_selected_modules':sorted(unchanged_modules),
      'prior_and_current_replay_partition_verified':True,
      'delivery':binding(a.delivery),'validator':binding(Path(__file__)),'compiler_version':r['compiler_version'],
      'toolchain':r['toolchain'],'allowed_axioms':sorted(ALLOWED),'modules':modules,'projects':projects,
      'endpoint_modules':endpoints,'required_final_endpoints':EXPECTED_FINALS,'all_audited_endpoints':EXPECTED_ENDPOINTS,
      'new_modules_built':5,'genuinely_new_math_modules':4,'shared_uncompiled_dependency_modules':0,'previously_checked_dependency_modules':1,'fresh_official_replays':replay['requested_replay_count'],
      'accepted_unchanged_official_replays':replay['accepted_unchanged_count'],'endpoints_audited':23,
      'local_Lean_launches':0,'original_queries':0,'P196_status':'UNRESOLVED','main_branch_integration_claimed':False,
      'canonical_workflow':binding(workflow),'workflow_member_present_in_original_artifact':workflow_member_present,
      'closure_source_byte_bindings_checked':94,'baseline_source_bytes_location':'Exact unchanged checkout, not claimed as members of the thin original artifact',
      'limitations':['Remote object identities are recorded; object bytes are not in this artifact.',
        'The selected canonical build has one return code; individual process exits are not invented.',
        'Official checker acceptance is remote evidence; no local replay is claimed.',
        'Runtime consumers still require exact source/theorem and implementation/ownership review.']}
    body=json.dumps(gate,indent=2,sort_keys=True)+'\n'
    if a.output.exists():assert a.output.read_text()==body,'Immutable output differs.'
    else:a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(body)
    print(json.dumps({'status':gate['status'],'gate':binding(a.output),'modules':5,'endpoints':23}))
if __name__=='__main__':main()
