#!/usr/bin/env python3
"""Validate actual canonical CI delivery; no Lean or construction query."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, json, stat, zipfile
HERE=Path.cwd()/'research/checkpoints/d64b-prefix818-gates'
PAYLOAD=HERE.parents[2]
MANIFEST_SHA='6d368e3dd1672a9062c50eb2df24459577c83079a6b96175637e12b979bad6de'
BASE='fb97c3a45929884ab6883676d0530749b93bbb14'
BRANCH='research/d64b-prefix818-gates'
ALLOWED={'propext','Classical.choice','Quot.sound'}
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
def binding(p):
    p=Path(p);return {'path':str(p.resolve()),'sha256':sha(p),'bytes':p.stat().st_size}
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()

def main():
    ap=argparse.ArgumentParser()
    for name in ['artifact-dir','archive','delivery','output','supplement-dir']:
        ap.add_argument('--'+name,type=Path,required=True)
    ap.add_argument('--commit',required=True)
    for name in ['run-id','run-attempt','job-id','artifact-id']:
        ap.add_argument('--'+name,type=int,required=True)
    a=ap.parse_args();ART=a.artifact_dir.resolve();mp=HERE/'manifest.json'
    assert sha(mp)==MANIFEST_SHA
    m=read(mp);delivery=read(a.delivery);run=delivery['run'];commit=delivery['commit']
    assert commit['sha']==a.commit and [x['sha'] for x in commit['parents']]==[m['expected_commit_parent']]
    assert run['id']==a.run_id and run['run_attempt']==a.run_attempt
    assert run['status']=='completed' and run['conclusion']=='success' and run['event']=='push'
    assert run['head_sha']==a.commit and run['head_branch']==BRANCH
    job=next(x for x in delivery['jobs']['jobs'] if x['id']==a.job_id)
    assert job['run_id']==a.run_id and job['status']=='completed' and job['conclusion']=='success'
    artifact=next(x for x in delivery['artifacts']['artifacts'] if x['id']==a.artifact_id)
    assert not artifact['expired'] and artifact['name']==f'd64b-prefix818-gates-{a.run_id}-{a.run_attempt}'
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
    control=HERE
    for p in control.rglob('*'):
        if p.is_file():assert (ART/'control'/p.relative_to(control)).read_bytes()==p.read_bytes()
    assert (ART/'workflow.yml').read_bytes()==(HERE.parents[2]/'.github/workflows/research-d64b-prefix818-gates.yml').read_bytes()
    assert sha(ART/'workflow.yml')==m['pinned_workflow_sha256']
    missing='historical_diagnostics/.github/workflows/research-d64b-prefix818-failed-module-diagnostics.yml'
    diag='.github/workflows/research-d64b-prefix818-failed-module-diagnostics.yml'
    assert not (ART/missing).exists()
    SUPP=a.supplement_dir.resolve();supplement=SUPP/'historical_workflow.yml'
    assert {p.relative_to(SUPP).as_posix() for p in SUPP.rglob('*') if p.is_file()}=={'historical_workflow.yml'}
    retained=m['retained_diagnostic_files'][diag]
    assert sha(supplement)==retained['sha256']
    assert blob(supplement.read_bytes())==retained['git_blob']
    assert supplement.stat().st_size==retained['bytes']
    assert supplement.read_bytes()==(PAYLOAD/diag).read_bytes()
    def artifact_file(rel):
        return supplement if Path(rel).as_posix()==missing else ART/rel
    supplements=[{'missing_zip_member':missing,'kind':'exact_pinned_source_historical_workflow',
      'source_commit':a.commit,'source_path':diag,'git_blob':retained['git_blob'],
      'file':binding(supplement),'reason':'Original upload omitted hidden .github diagnostic file.'}]
    for path,row in m['retained_diagnostic_files'].items():
        q=artifact_file(Path('historical_diagnostics')/path)
        assert sha(q)==row['sha256'] and blob(q.read_bytes())==row['git_blob'],path
        assert q.stat().st_size==row['bytes'],path
    rp=ART/'verification.json';r=read(rp);sp=ART/'source_bound_receipt.json';s=read(sp);p=read(ART/'preflight.json')
    assert s['status']=='VERIFIED_CHANGED_ONLY' and not s['errors']
    assert s['repository']==m['repository']=='taco-jpg/p196-algorithm'
    assert s['source_commit']==r['source_commit']==p['source_commit']==a.commit
    assert s['base_commit']==r['base']==p['base_commit']==m['base_commit']==BASE
    assert s['branch']==p['branch']==m['branch']==BRANCH
    assert s['run_id']==str(a.run_id) and s['run_attempt']==str(a.run_attempt)
    assert s['verification_sha256']==sha(rp) and s['manifest_sha256']==MANIFEST_SHA
    assert s['P196_status']=='UNRESOLVED' and s['main_branch_integration_claimed'] is False
    assert s['local_receipts_are_historical_only'] is True
    assert s['remote_module_build_exit_codes_invented'] is False and s['local_replay_claimed'] is False
    for k in ['catalog_outcome','preflight_outcome','verification_outcome']:assert s[k]=='success'
    assert (ART/'verification_exit_code.txt').read_text().strip()=='0'
    assert p['status']=='PASS_EXACT_SOURCE_AND_BRANCH_BINDING' and p['manifest_sha256']==MANIFEST_SHA
    assert p['closure_modules']==len(m['modules'])==205 and p['existing_baseline_modules']==77
    assert r['status']=='passed' and r['mode']=='changed' and not r['errors']
    assert r['toolchain']==m['toolchain']=='leanprover/lean4:v4.19.0'
    assert set(r['allowed_axioms'])==set(m['allowed_axioms'])==ALLOWED
    assert r['verification_script_sha256']==m['canonical_verifier_sha256']==sha(ART/'canonical_tools/verify.py')
    for name,expected in m['unchanged_tools_git_blobs'].items():
        assert blob((ART/'canonical_tools'/name).read_bytes())==expected
    assert missing in {row['path'] for row in s['files']}
    for row in s['files']:
        rel=Path(row['path']);assert not rel.is_absolute() and '..' not in rel.parts
        q=artifact_file(rel);assert sha(q)==row['sha256'] and q.stat().st_size==row['bytes']
    for module,row in m['modules'].items():
        q=ART/'source'/row['path']
        assert sha(q)==r['source_modules_sha256'][module]==row['sha256']
        assert blob(q.read_bytes())==row['git_blob'] and q.stat().st_size==row['bytes']
        if not row['present_in_base']:assert q.read_bytes()==(PAYLOAD/row['path']).read_bytes()
    new=set(m['new_modules']);assert len(new)==128
    assert new==set(p['new_modules'])==set(r['requested_build_modules'])==set(s['requested_build_modules'])==set(s['module_objects'])
    assert s['phases']==r['phases'] and s['endpoint_audits']==r['endpoint_audits']
    assert set(r['phases'])=={'rules','build','kernel_replay','axioms'}
    for phase in r['phases'].values():assert phase['status']=='passed' and not phase.get('errors',[])
    build=r['phases']['build'];replay=r['phases']['kernel_replay']
    assert build['returncode']==0 and build['selected_module_count']==128
    assert replay['module_count']==128 and replay['incomplete_count']==0
    assert replay['accepted_unchanged_count']+replay['requested_replay_count']==128
    assert set(replay['accepted_module_keys'])==new
    assert s['official_replay_counts']=={'fresh':replay['requested_replay_count'],'accepted_unchanged':replay['accepted_unchanged_count']}
    ledger=read(ART/'kernel-replay-ok.json');modules={}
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
            'fresh_for_all_selected_modules':replay['accepted_unchanged_count']==0},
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
    assert len(endpoints)==r['phases']['axioms']['endpoint_entries_checked']==11
    assert s['endpoint_modules']==endpoints and set(m['required_final_endpoints'])<=set(endpoints)
    log=(ART/'verification.log').read_text()
    assert '[axioms] 11 endpoints checked' in log and 'ALL CHECKS PASSED (changed files only, against '+BASE+')' in log
    gate={'schema':'p196-canonical-remote-proof-gate-v1','status':'PASS_EXACT_REMOTE_CANONICAL_BUILD_REPLAY_AND_AXIOMS',
      'evidence_kind':'canonical_remote','scope':'128 changed branch modules, including127 new proof sources and one previously checked dependency, and11 named endpoints; no full-repository or P196-resolution claim.',
      'repository':s['repository'],'source_commit':a.commit,'base_commit':BASE,'branch':BRANCH,
      'run_id':a.run_id,'run_attempt':a.run_attempt,'job_id':a.job_id,'artifact_id':a.artifact_id,'run_url':s['run_url'],
      'archive':binding(a.archive),'source_closure_manifest':binding(mp),'source_bound_receipt':binding(sp),
      'canonical_report':binding(rp),'canonical_log':binding(ART/'verification.log'),'preflight':binding(ART/'preflight.json'),
      'delivery_supplements':supplements,
      'delivery':binding(a.delivery),'validator':binding(Path(__file__)),'compiler_version':r['compiler_version'],
      'toolchain':r['toolchain'],'allowed_axioms':sorted(ALLOWED),'modules':modules,'projects':projects,
      'endpoint_modules':endpoints,'required_final_endpoints':m['required_final_endpoints'],
      'new_modules_built':128,'fresh_official_replays':replay['requested_replay_count'],
      'accepted_unchanged_official_replays':replay['accepted_unchanged_count'],'endpoints_audited':11,
      'local_Lean_launches':0,'original_queries':0,'P196_status':'UNRESOLVED','main_branch_integration_claimed':False,
      'limitations':['One hidden historical diagnostic workflow was absent from the original ZIP; its exact pinned-source bytes are independently supplied and bound in delivery_supplements.',
        'Remote object identities are recorded; object bytes are not in this artifact.',
        'The selected canonical build has one return code; individual process exits are not invented.',
        'Official checker acceptance is remote evidence; no local replay is claimed.',
        'Runtime consumers still require exact source/theorem and implementation/ownership review.']}
    body=json.dumps(gate,indent=2,sort_keys=True)+'\n'
    if a.output.exists():assert a.output.read_text()==body,'Immutable output differs.'
    else:a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_text(body)
    print(json.dumps({'status':gate['status'],'gate':binding(a.output),'modules':128,'endpoints':11}))
if __name__=='__main__':main()
