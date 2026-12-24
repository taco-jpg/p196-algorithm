#!/usr/bin/env python3
"""Reuse the completed147-test execution only under exact tooling byte identity."""
import hashlib,io,json,pathlib,re,subprocess,sys,zipfile
from bind_current_head_extension import api,download_artifact
root=pathlib.Path(sys.argv[1]).resolve();out=pathlib.Path(sys.argv[2]).resolve()
PARENT='06cb407aabc0d84d11b574b14bdc66c34f7188d5'
def need(v,m):
 if not v:raise AssertionError(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def git(*a):return subprocess.check_output(['git','-C',str(root),*a])
def tree(ref):
 result={}
 for row in git('ls-tree','-rz',ref,'--','tools').split(b'\0'):
  if row:
   meta,p=row.split(b'\t',1);mode,kind,h=meta.decode().split();need(kind=='blob','nonblob tooling');result[p.decode()]=h
 return result
old=tree(PARENT);current_paths={p for p in git('ls-files','--cached','--others','--exclude-standard','-z').decode().split('\0') if p.startswith('tools/')}
need(set(old)==current_paths,'tooling file universe changed')
for p,h in old.items():
 raw=(root/p).read_bytes();need(hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==h,'tested tooling input changed: '+p)
run=api('actions/runs/51585764406');job=api('actions/jobs/159438636767');artifact=api('actions/artifacts/17768256137')
need(run['head_sha']=='7056b3c0924fa06ad486a59f955a355de67c7f6e' and run['status']=='completed' and run['conclusion']=='success','prior tooling run changed')
need(job['run_id']==run['id'] and job['conclusion']=='success' and any(s['name']=='Run complete current tooling regression suite' and s['conclusion']=='success' for s in job['steps']),'tooling step did not pass')
ziphash='0958e2d3be419cb36add7f0333b751d0880f7fbd9b47e893954f9dc556523a43'
need(artifact['workflow_run']['id']==run['id'] and artifact['digest']=='sha256:'+ziphash and not artifact['expired'],'prior evidence artifact changed')
payload=download_artifact(artifact['id']);need(sha(payload)==ziphash,'prior artifact digest differs')
out.mkdir(parents=True,exist_ok=True);(out/'prior-06cb-evidence.zip').write_bytes(payload)
with zipfile.ZipFile(io.BytesIO(payload)) as z:
 names=[n for n in z.namelist() if n=='tooling.log' or n.endswith('/tooling.log')]
 need(len(names)==1,'ambiguous tooling log');log=z.read(names[0])
need(sha(log)=='8476ed33b07b578e0e18009c3c403d9bec14c6ce70fbbe69ea556e747aee5f14' and re.search(rb'Ran 147 tests in',log) and re.search(rb'\nOK\s*$',log),'147-test log identity differs')
(out/'tooling.log').write_bytes(log)
record={'status':'passed-exact-input-reuse','tests_passed':147,'new_test_execution':False,'source_run_id':run['id'],'source_job_id':job['id'],'source_controller_commit':run['head_sha'],'published_audited_commit':PARENT,'artifact_id':artifact['id'],'artifact_zip_sha256':ziphash,'tooling_log_sha256':sha(log),'tooling_paths':len(old),'tooling_git_blobs':old,'scope':'Unchanged tooling code and bundled fixtures. Current source/catalog/reference/checkpoint/preservation and whole-tree gates run separately.'}
(out/'tooling-reuse.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps({k:v for k,v in record.items() if k!='tooling_git_blobs'},sort_keys=True))
