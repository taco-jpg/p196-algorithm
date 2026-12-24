#!/usr/bin/env python3
"""Apply a narrowly guarded documentation/evidence refresh; never run a compiler."""
import base64,hashlib,json,os,pathlib,subprocess,sys,urllib.request
root=pathlib.Path(sys.argv[1]).resolve();ctl=pathlib.Path(sys.argv[2]).resolve();out=pathlib.Path(sys.argv[3]).resolve()
BASE='0917dc08877b51075682104beba7dcd12ceeb643'
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def git(*a):return subprocess.check_output(['git','-C',str(root),*a])
def need(v,m):
 if not v:raise AssertionError(m)
need(git('rev-parse','HEAD').decode().strip()==BASE,'wrong source cutoff')
need(git('rev-parse','HEAD^{tree}').decode().strip()=='fea3db066c485be58bb4d46faee06b5cb463cf6e','published tree changed')
need(not git('status','--porcelain'),'unclean candidate')
o=json.loads((ctl/'audit/archive17_overlay.json').read_bytes());applied=[]
def get(h):
 req=urllib.request.Request('https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/'+h,headers={'Accept':'application/vnd.github+json','Authorization':'Bearer '+os.environ['GH_TOKEN'],'User-Agent':'P196-archive-evidence'})
 with urllib.request.urlopen(req,timeout=60) as r:v=json.load(r)
 need(v['encoding']=='base64','blob encoding');b=base64.b64decode(v['content']);need(blob(b)==h==v['sha'],'blob identity');return b
need(o['base_commit']==BASE,'overlay source')
approved={'docs/ARCHIVE_VERIFICATION.md','docs/VERIFICATION.md','docs/CURRENT_STATE.md','docs/RESEARCH_GUIDE.md','docs/verification_evidence.json','docs/audit/ARCHIVED_LEAN.md','docs/audit/archive_collection_17.json'}
need(set(e['path'] for e in o['entries'])==approved,'overlay scope changed')
before={}
for e in o['entries']:
 p=root/e['path'];old=p.read_bytes() if p.exists() else None
 need((None if old is None else blob(old))==e['expected_before_blob'],'unexpected before bytes '+e['path'])
 before[e['path']]=old
 value=get(e['sha']);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(value)
 applied.append({'path':e['path'],'before_git_blob':e['expected_before_blob'],'after_git_blob':blob(value),'sha256':sha(value)})
receipt_raw=(root/'docs/audit/archive_collection_17.json').read_bytes()
need(sha(receipt_raw)=='c0016876e5615948672b2f58d4c8c9be5155f96d9d972a0261b7112d85ee1d37','validated receipt bytes changed')
r=json.loads(receipt_raw);need((r['verified_package_count'],r['verified_archived_modules'],r['verified_final_endpoints'])==(17,5053,34),'coverage changed')
need(r['independent_reconciliation']['status']=='passed' and r['status']=='partial-verification-complete-aggregate-failed','acceptance boundary')
need(r['collector']['selection_job_conclusion']=='success' and r['collector']['canonical_aggregate_status']=='failed' and r['collector']['canonical_aggregate_exit_code']==1,'collector status boundary')
need(r['current_repository_scope_commit']==BASE,'receipt target')
need(sha((root/r['archive_path']).read_bytes())==r['archive_sha256'],'archive payload changed')
need(sha((root/'tools/verify_archive.py').read_bytes())==r['independent_reconciliation']['archive_runner_sha256'],'archive runner changed')
for n,h in r['independent_reconciliation']['configuration_sha256'].items():need(sha((root/'lean'/n).read_bytes())==h,'config changed')
for n,h in r['independent_reconciliation']['verification_tools_sha256'].items():need(sha((root/'tools'/n).read_bytes())==h,'verifier changed')
for n,h in r['independent_reconciliation']['active_dependency_sha256'].items():need(sha((root/'lean'/(n.replace('.','/')+'.lean')).read_bytes())==h,'dependency changed')
old_path='docs/audit/archive_receipt_collection.json'
need((root/old_path).read_bytes()==git('show',BASE+':'+old_path),'old9 receipt changed')
need(sha((root/old_path).read_bytes())==r['preceding_collection']['sha256'],'old9 digest')
for p in r['selected_package_evidence']:
 for f in p['files'].values():
  b=f['raw_utf8'].encode();need(len(b)==f['bytes'] and sha(b)==f['sha256'],'retained raw payload changed')
ag=r['canonical_aggregate'];need(sha(ag['raw_utf8'].encode())==ag['sha256'],'aggregate payload changed')
old=json.loads(before['docs/verification_evidence.json']);new=json.loads((root/'docs/verification_evidence.json').read_bytes())
for key in ('current_active_scope','completed_active_evidence_binding','current_organization_checks'):
 need(old[key]==new[key],'active proof/tooling metadata changed '+key)
need((root/'docs/audit/publication_current_binding.json').read_bytes()==git('show',BASE+':docs/audit/publication_current_binding.json'),'active binding changed')
record={'status':'applied','base_commit':BASE,'files':applied,'archived_packages':17,'archived_modules':5053,'archived_endpoints':34,'complete_archive_aggregate':'failed','missing_packages':14,'active_proof_inputs_changed':False,'tools_changed':False,'new_compilation':False,'receipt_sha256':sha(receipt_raw)}
out.write_text(json.dumps(record,indent=2,sort_keys=True)+'\n');print(json.dumps(record,sort_keys=True))
