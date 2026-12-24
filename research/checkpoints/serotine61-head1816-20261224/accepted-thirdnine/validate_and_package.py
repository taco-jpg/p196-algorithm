from pathlib import Path
from datetime import datetime, timezone
import json, hashlib, tarfile, gzip, io, re, zipfile

root=Path('/workspace/scratch/65c209076912/recovery')
out=root/'accepted-thirdnine'
out.mkdir(exist_ok=True)
members={}
pairs=[]
runs=[]

def ident(data):
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}
def put(name,data):
    assert name not in members
    members[name]=data
def add_run(name,artifact_id,artifact_sha,expected_modules):
    base=root/name
    report_bytes=(base/'gate/execution.json').read_bytes()
    report=json.loads(report_bytes)
    archive=Path('/tmp/p196-r61-minimal3-run1.zip').read_bytes()
    assert ident(archive)['sha256']==artifact_sha
    raw_zip=zipfile.ZipFile(io.BytesIO(archive))
    assert len(raw_zip.namelist())==len(set(raw_zip.namelist()))
    assert raw_zip.read('gate/execution.json')==report_bytes
    input_bytes=raw_zip.read('gate/inputs/manifest.json')
    input_manifest=json.loads(input_bytes)
    assert ident(input_bytes)==report['manifest']
    assert report['github_run_id']=='51660679582'
    assert report['status']=='FAIL_STOPPED_AT_FIRST_FAILURE'
    assert report['new_modules_accepted']==1 and report['new_theorem_endpoints_accepted']==5
    assert report['checker']['commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f'
    assert report['checker']['actual_binary']['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
    assert report['github_sha']=='57a4c4402614e3fb5655364831d777888ec5bc78'
    assert report['accepted_dependency_compilations']==report['accepted_dependency_replays']==0
    accepted=[r for r in report['modules'] if r['status']=='PASS_NEW_MODULE']
    assert [r['module'] for r in accepted]==expected_modules
    run={'name':name,'run_id':report['github_run_id'],'source_commit':report['github_sha'],
         'whole_run_status':report['status'],'artifact_id':artifact_id,'artifact':ident(archive),
         'execution_report':ident(report_bytes),'accepted_modules':expected_modules,
         'new_public_endpoints':report['new_theorem_endpoints_accepted'],
         'failure_preserved':report.get('error')}
    runs.append(run)
    for f in sorted(base.rglob('*')):
        if not f.is_file(): continue
        rel=f.relative_to(base).as_posix()
        if (rel in ['job_start.json','cgroup_setup.json','static_preflight.json','gate/execution.json'] or
            rel.startswith(('gate/logs/','gate/receipts/','gate/audits/')) or
            rel.startswith('gate/inputs/') and f.suffix in ['.json','.py']):
            data=f.read_bytes()
            assert data==raw_zip.read(rel), rel
            put('prior_runs/'+name+'/'+rel,data)
    for m in accepted:
        source=(base/'gate/lean'/m['materialized_source']).read_bytes()
        obj=(base/'gate/lean'/m['materialized_object']).read_bytes()
        assert source==raw_zip.read('gate/lean/'+m['materialized_source'])
        assert obj==raw_zip.read('gate/lean/'+m['materialized_object'])
        original=next(t for t in input_manifest['ordered_targets'] if t['module']==m['module'])
        for field in ['source','imports','endpoints','private_helper_user_names']:
            assert original[field]==m[field]
        assert ident(source)==m['source'] and ident(obj)==m['actual_object']
        assert m['source']['sha256']=='50de5d3b08168349ec490f5af86d3239a20418ecb0355fe1f3a4d550e6bf496a'
        assert m['actual_object']['sha256']=='516154372383bc7bb8ab510d4bf0f9ab7fb103fd1eaae6ee4dea7c214d86cc7e'
        assert m['private_helpers_replayed']==3
        assert set(m['endpoints'])==set(m['axiom_audit'])
        assert all(set(a)<= {'propext','Classical.choice','Quot.sound'} for a in m['axiom_audit'].values())
        labels=[m['module'].replace('.','_')+'_'+s for s in ['compile','official_replay','imported_axiom_audit']]
        for label in labels:
            stages=[s for s in report['stages'] if s['label']==label]
            assert len(stages)==1
            s=stages[0]
            assert s['status']=='PASS' and s['exit_code']==0 and s['watched_unchanged']
            assert s['timed_out'] is False and s['watched_before']==s['watched_after']
            raw_receipt='gate/receipts/'+Path(s['log']).with_suffix('.json').name
            assert json.loads(raw_zip.read(raw_receipt))==s
            assert ident((base/'gate'/s['log']).read_bytes())==s['log_identity']
            for dependency in input_manifest['accepted_dependencies']:
                for kind in ['source','object']:
                    keys=[k for k in s['watched_before'] if k.endswith('/gate/lean/'+dependency[kind+'_relative'])]
                    assert len(keys)==1
                    assert s['watched_before'][keys[0]]=={'bytes':dependency[kind+'_bytes'],'sha256':dependency[kind+'_sha256']}
            source_keys=[k for k in s['watched_before'] if k.endswith('/gate/lean/'+m['materialized_source'])]
            assert len(source_keys)==1 and s['watched_before'][source_keys[0]]==m['source']
            if label.endswith('_compile') or label.endswith('_imported_axiom_audit'):
                assert '-DwarningAsError=true' in s['command'] and '-DElab.async=false' in s['command']
            if not label.endswith('_compile'):
                keys=[k for k in s['watched_before'] if k.endswith('/gate/lean/'+m['materialized_object'])]
                assert len(keys)==1 and s['watched_before'][keys[0]]==m['actual_object']
            if label.endswith('_official_replay'):
                keys=[k for k in s['watched_before'] if k.endswith('/gate/tool/lean4checker')]
                assert len(keys)==1 and s['watched_before'][keys[0]]==report['checker']['actual_binary']
                assert s['command'][1:]==['--verbose',m['module']]
            if label.endswith('_imported_axiom_audit'):
                audit_path='gate/audits/'+Path(s['command'][-1]).name
                audit=raw_zip.read(audit_path)
                expected='import '+m['module']+'\n\n'+''.join('#print axioms '+n+'\n' for n in m['endpoints'])
                assert audit.decode()==expected and ident(audit)==m['audit_source']
                audit_log=raw_zip.read('gate/'+s['log']).decode()
                observed={n:[a.strip() for a in ax.split(',') if a.strip()] for n,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",audit_log)}
                assert observed==m['axiom_audit']
        bs='dependencies/'+m['materialized_source'];bo='dependencies/'+m['materialized_object']
        put(bs,source);put(bo,obj)
        pairs.append({'module':m['module'],'imports':m['imports'],'source_relative':m['materialized_source'],
          'object_relative':m['materialized_object'],'bundle_source':bs,'bundle_object':bo,
          'source_sha256':m['source']['sha256'],'source_bytes':m['source']['bytes'],
          'object_sha256':m['actual_object']['sha256'],'object_bytes':m['actual_object']['bytes'],
          'compiler_reexecution_permitted':False,'replay_reexecution_permitted':False,'new_credit_on_reuse':False,
          'reuse_status':'EXACT_ACTUAL_PASSED_COMPILE_SAME_OBJECT_REPLAY_AND_IMPORTED_PUBLIC_AUDIT',
          'source_origins':[{'kind':'hosted_checkpoint_source','path':m['repository_source'],
             'ref':report['github_sha'],'source_sha256':m['source']['sha256']}],
          'original_acceptance':{'kind':'passed_module_in_partial_hosted_run' if report.get('error') else 'passed_module_in_successful_hosted_run',
             'run_id':report['github_run_id'],'artifact_id':artifact_id,'source_commit':report['github_sha'],
             'module_status':m['status'],'artifact':ident(archive),'execution_report':ident(report_bytes),
             'input_manifest':ident((base/'gate/inputs/manifest.json').read_bytes()),
             'endpoint_axioms':m['axiom_audit'],'private_helpers':m.get('private_helper_user_names',[]),'stages':labels}})
    for m in report['modules']:
        if m['status']=='FAILED_INCOMPLETE_NOT_ACCEPTED':
            failed_source=raw_zip.read('gate/lean/'+m['materialized_source'])
            assert ident(failed_source)==m['source']
            assert m['module']=='P196.N228ClosingPair1816.ThirdNineExcludedScalar'
            assert 'gate/lean/'+m['materialized_object'] not in raw_zip.namelist()
            put('prior_runs/'+name+'/failed_sources/'+m['materialized_source']+'.txt',failed_source)

add_run('minimal3-run1',17796934902,'fd3934bc6ba54909170deb5998803f149327b3effb73aac58b9cf058fe05471b',
        ['P196.N228ClosingPair1816.ThirdNine'])

archive=out/'accepted_thirdnine.tar.gz'
with archive.open('wb') as raw:
    with gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,filename='') as gz:
        with tarfile.open(fileobj=gz,mode='w') as tf:
            for name,data in sorted(members.items()):
                ti=tarfile.TarInfo(name);ti.size=len(data);ti.mtime=0;ti.mode=0o644
                tf.addfile(ti,io.BytesIO(data))
manifest={'schema':'p196-serotine61-exact-accepted-thirdnine-pair/v1','status':'ACTUAL_ACCEPTANCE_INSPECTED_NO_PROOF_RERUN',
          'prepared_utc':datetime.now(timezone.utc).isoformat(),'accepted_pairs':pairs,'runs':runs,
          'bundle':{**ident(archive.read_bytes()),'path':'../accepted-thirdnine/accepted_thirdnine.tar.gz',
            'artifact_path':'inputs/accepted_thirdnine.tar.gz','members':{name:ident(data) for name,data in sorted(members.items())}},
          'native_compiler_processes':0,'native_checker_processes':0,'new_mathematical_credit':False,
          'p196_decided':False,'remote_mutations':False,
          'policy':'Reuse exact accepted pairs only; preserve raw whole-run failures independently; no accepted rebuild or replay.'}
(out/'manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print(json.dumps({'bundle':ident(archive.read_bytes()),'manifest':ident((out/'manifest.json').read_bytes()),
                  'members':len(members),'accepted_pairs':[{k:p[k] for k in ['module','source_sha256','object_sha256']} for p in pairs],
                  'new_public_endpoints':sum(r['new_public_endpoints'] for r in runs)},indent=2))
