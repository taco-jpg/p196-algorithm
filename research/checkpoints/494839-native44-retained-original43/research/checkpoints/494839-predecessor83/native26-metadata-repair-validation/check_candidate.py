from pathlib import Path
import hashlib,json,resource,subprocess,sys,time
BASE=Path(__file__).resolve().parent
INPUT=BASE/'inputs'
REPO=BASE/'repository'
RESULT=BASE/'results'

def pin(raw):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
def save(path,value):
    raw=(json.dumps(value,sort_keys=True,indent=2)+'\n').encode();path.write_bytes(raw);return pin(raw)
def bounded():resource.setrlimit(resource.RLIMIT_AS,(2147483648,2147483648))
def invoke(label):
    argv=[sys.executable,'tools/audit_checkpoints.py','--check','--write'];started=time.monotonic()
    p=subprocess.run(argv,cwd=REPO,capture_output=True,timeout=120,preexec_fn=bounded)
    elapsed=time.monotonic()-started
    (RESULT/(label+'.stdout.log')).write_bytes(p.stdout);(RESULT/(label+'.stderr.log')).write_bytes(p.stderr)
    raw=(REPO/'docs/audit/checkpoint_audit.json').read_bytes();(RESULT/(label+'.audit.json')).write_bytes(raw);d=json.loads(raw)
    bad=[{'manifest':x['manifest'],'status':x['status'],'declared_path':x['declared_path']} for x in d['records'] if x['status'] in ('missing','digest-mismatch','size-mismatch')]
    unsupported=[x['path'] for x in d['manifests'] if x['status']=='needs-schema-review']
    return {'command':argv,'returncode':p.returncode,'elapsed_seconds':elapsed,'timeout_seconds':120,'memory_limit_bytes':2147483648,'audit':pin(raw),'stdout':pin(p.stdout),'stderr':pin(p.stderr),'manifest_count':d['manifest_count'],'file_record_count':d['file_record_count'],'failure_count':d['failure_count'],'status_counts':d['status_counts'],'diagnostic_records':bad,'unsupported_manifests':unsupported}

def main():
    assert not REPO.exists(),'Do not silently repeat this scoped execution.'
    cfg=json.loads((INPUT/'INPUTS.json').read_text());cache={}
    for n in range(cfg['cached_chunks']):cache.update(json.loads((INPUT/('cache-'+str(n).zfill(3)+'.json')).read_text()))
    for sha,s in cache.items():assert pin(s.encode())['git_blob']==sha
    assert len(cfg['original_files'])==193
    REPO.mkdir();RESULT.mkdir();materialized={}
    def install(path,sha,expected=None):
        raw=cache[sha].encode();p=pin(raw);assert p['git_blob']==sha
        if expected:
            for k,v in expected.items():
                if k in p:assert p[k]==v,(path,k)
        target=REPO/path;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(raw);materialized[path]=p
    for row in cfg['original_files']:install(row['path'],row['git_blob'],row)
    integration='research/checkpoints/494839-w20-after34-26-gate/INTEGRATION_MANIFEST.json'
    install(integration,'7d721a856fff326af078efd5261d474f10246819')
    install('tools/audit_checkpoints.py','7b5233d831e98683d967fc9507008f9a47165493',cfg['source_plan']['unchanged_auditor'])
    subprocess.run(['git','init','-q'],cwd=REPO,check=True,capture_output=True,timeout=30)
    before=invoke('before')
    for e in cfg['source_plan']['entries']+cfg['additional_entries']:
        if e['sha'] is None:
            target=REPO/e['path'];assert pin(target.read_bytes())==e['original_pin'];target.unlink();materialized.pop(e['path'])
        else:install(e['path'],e['sha'],e.get('pin'))
    after=invoke('after')
    manifest=save(RESULT/'MATERIALIZED_CANDIDATE_FILES.json',{'schema':'p196-after34-26-scoped-candidate-file-identities-v1','candidate':cfg['candidate'],'tree':cfg['tree'],'files':materialized,'full_repository_materialized':False})
    planned=cfg['source_plan']['diagnostics']
    expected_failed=set(x['path'] if isinstance(x,dict) and 'path'in x else x for x in planned) if isinstance(planned,list) else None
    status='PASS' if before['returncode']==1 and before['failure_count']==34 and after['returncode']==0 and after['failure_count']==0 and after['file_record_count']==348 else 'FAIL'
    receipt={'schema':'p196-after34-26-scoped-original-auditor-execution-v1','status':status,'candidate':cfg['candidate'],'candidate_tree':cfg['tree'],'original_failed_source':'a7e45ee436a757b4b98a92705dfaeccce6bf2039','source_plan':pin((Path('/workspace/scratch/494839441414/semantic_recovery/actual26_metadata_repair/REPAIR_PLAN.json')).read_bytes()),'auditor':pin((REPO/'tools/audit_checkpoints.py').read_bytes()),'script':pin(Path(__file__).read_bytes()),'before':before,'after':after,'materialized_candidate_files':manifest,'scope':{'original_checkpoint_files':193,'original_integration_record':1,'affected_original_diagnostics':34,'current_records':166,'historical_unique_file_bindings':182,'historical_original_declarations':263,'all_original_diagnostics_resolved':status=='PASS','full_repository_materialized':False,'whole_repository_maintenance_pass_claimed':False,'whole_repository_hosted_audit_still_required':True},'side_effects':{'native_invocations':0,'original_artifact_downloads':0,'archive_reads':0,'fixture_reruns':0,'source_parser_reruns':0,'object_key_recomputations':0,'live_cache_or_ledger_mutations':0,'ref_changes':0}}
    p=save(RESULT/'EXECUTION.json',receipt);print(json.dumps({'receipt':p,'status':status,'before':{k:before[k] for k in ('returncode','manifest_count','file_record_count','failure_count','elapsed_seconds')},'after':{k:after[k] for k in ('returncode','manifest_count','file_record_count','failure_count','elapsed_seconds')},'local_results':str(RESULT)},indent=2))
    if status!='PASS':raise SystemExit(1)

if __name__=='__main__':main()
