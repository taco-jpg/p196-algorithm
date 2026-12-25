from pathlib import Path
import hashlib,json,resource,subprocess,sys,time
B=Path(__file__).resolve().parent;R=B/'scoped_repository';M='research/checkpoints/494839-w20-after34-26-gate/metadata-placement/HISTORICAL_BINDINGS_MANIFEST.json'
def pin(b):return dict(git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),bytes=len(b),sha256=hashlib.sha256(b).hexdigest())
def save(p,x):b=(json.dumps(x,indent=2,sort_keys=True)+'\n').encode();p.write_bytes(b);return pin(b)
assert not R.exists()
c=json.loads((B/'LOCAL_TEXT_CACHE.json').read_text())['files'];c.update(json.loads((B/'REMOTE_TEXT_CACHE.json').read_text()))
raw=(B/'CORRECTED_BINDINGS.json').read_bytes();assert pin(raw)['git_blob']=='6587d2f441d4b2f901858d053149741db7b79d8c'
v=json.loads(raw);assert len(v['files'])==182 and len(v['historical_resolution_records'])==263
R.mkdir();m=R/M;m.parent.mkdir(parents=True);files={}
for n,p in v['files'].items():
 q=(m.parent/n).resolve();assert q.is_relative_to(R)
 b=c[p['git_blob']]['text'].encode();assert pin(b)==p
 q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b);files[str(q.relative_to(R))]=p
m.write_bytes(raw);files[M]=pin(raw)
a=Path('/workspace/scratch/494839441414/semantic_recovery/actual26_metadata_repair/audit_checkpoints.original.py').read_bytes();assert pin(a)['git_blob']=='7b5233d831e98683d967fc9507008f9a47165493'
(R/'tools').mkdir();(R/'tools/audit_checkpoints.py').write_bytes(a);subprocess.run(['git','init','-q'],cwd=R,check=True,timeout=30)
def limit():resource.setrlimit(resource.RLIMIT_AS,(2147483648,2147483648))
cmd=[sys.executable,'tools/audit_checkpoints.py','--check','--write'];t=time.monotonic();r=subprocess.run(cmd,cwd=R,capture_output=True,timeout=120,preexec_fn=limit)
(B/'audit.stdout.log').write_bytes(r.stdout);(B/'audit.stderr.log').write_bytes(r.stderr)
ar=(R/'docs/audit/checkpoint_audit.json').read_bytes();(B/'AUDIT_RESULT.json').write_bytes(ar);j=json.loads(ar)
ok=r.returncode==0 and j['failure_count']==0 and j['file_record_count']==182
out=dict(schema='p196-native26-two-path-scoped-auditor-execution-v1',status='PASS' if ok else 'FAIL',source_commit='5d53fd7b7acde66d662b0f0cd4dddde3affa12ff',corrected_manifest=pin(raw),original_manifest=pin((B/'ORIGINAL_BINDINGS.json').read_bytes()),auditor=pin(a),script=pin(Path(__file__).read_bytes()),command=cmd,returncode=r.returncode,elapsed_seconds=time.monotonic()-t,timeout_seconds=120,memory_limit_bytes=2147483648,audit=pin(ar),stdout=pin(r.stdout),stderr=pin(r.stderr),manifest_count=j['manifest_count'],file_record_count=j['file_record_count'],failure_count=j['failure_count'],status_counts=j['status_counts'],materialized_files=save(B/'MATERIALIZED_FILES.json',files),whole_repository_materialized=False,whole_repository_maintenance_pass_claimed=False,whole_repository_hosted_audit_required=True,original_hosted_failures=2,native_invocations=0,fixture_reruns=0,source_parser_reruns=0,archive_reads=0,original_artifact_acquisitions=0,object_key_recomputations=0,accepted_payload_reads=0,cache_or_ledger_mutations=0,ref_changes=0)
p=save(B/'EXECUTION.json',out);print(json.dumps(dict(receipt=p,status=out['status'],records=j['file_record_count'],failures=j['failure_count'],returncode=r.returncode,elapsed=out['elapsed_seconds'])))
raise SystemExit(0 if ok else 1)

