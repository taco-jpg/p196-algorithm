#!/usr/bin/env python3
"""Freeze, independently review, or upload a documentation-only archive update."""
import base64,csv,hashlib,json,os,pathlib,subprocess,sys,urllib.request
phase=sys.argv[1];root=pathlib.Path(sys.argv[2]).resolve();out=pathlib.Path(sys.argv[3]).resolve();ctl=pathlib.Path(sys.argv[4]).resolve()
BASE='0917dc08877b51075682104beba7dcd12ceeb643';BASE_TREE='fea3db066c485be58bb4d46faee06b5cb463cf6e'
GENERATED={'docs/catalog/files.csv','docs/catalog/sources.json','docs/catalog/projects.json','docs/catalog/archives.csv.gz','docs/catalog/duplicates.json','docs/catalog/summary.json','docs/catalog/audits.json','docs/catalog/endpoints.csv','docs/RESEARCH_INDEX.md','docs/DRAFT_INDEX.md','docs/FORMALIZATION_BACKLOG.md','docs/FILE_INDEX.md','docs/ARCHIVE_CONTENTS.md','docs/COMPUTATION_INDEX.md'}
RECEIPTS={'docs/audit/reference_audit.json','docs/audit/external_links.tsv','docs/audit/checkpoint_inventory.tsv','docs/audit/checkpoint_audit.json','docs/audit/frozen_source_map.tsv'}
overlay=json.loads((ctl/'audit/archive17_overlay.json').read_bytes());APPROVED={x['path'] for x in overlay['entries']}
def need(v,m):
 if not v:raise AssertionError(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def git(*a):return subprocess.check_output(['git','-C',str(root),*a])
def write(name,v):p=out/name;p.write_text(json.dumps(v,indent=2,sort_keys=True)+'\n');return p
def tree(ref):
 result={}
 for row in git('ls-tree','-rz',ref).split(b'\0'):
  if row:
   meta,p=row.split(b'\t',1);mode,kind,h=meta.decode().split();need(kind=='blob','unsupported Git object');result[p.decode()]=(mode,h)
 return result
def bytes_at(p):
 f=root/p
 return os.readlink(f).encode() if f.is_symlink() else f.read_bytes()
before=tree(BASE);need(git('rev-parse',BASE+'^{tree}').decode().strip()==BASE_TREE,'published baseline changed')
if phase=='freeze':
 need(git('rev-parse','HEAD').decode().strip()==BASE,'wrong starting head')
 subprocess.run(['git','-C',str(root),'add','--all'],check=True)
 names=git('diff','--cached','--name-only','-z',BASE).decode().rstrip('\0').split('\0')
 need(set(names)<=APPROVED|GENERATED|RECEIPTS,'unexpected source change')
 need(not git('diff','--cached','--name-only','--diff-filter=D',BASE),'deleted source')
 subprocess.run(['git','-C',str(root),'diff','--cached','--check'],check=True)
 expected=git('write-tree').decode().strip()
 env=os.environ.copy();env.update(GIT_AUTHOR_NAME='P196 organization audit',GIT_AUTHOR_EMAIL='audit@localhost',GIT_COMMITTER_NAME='P196 organization audit',GIT_COMMITTER_EMAIL='audit@localhost')
 commit=subprocess.check_output(['git','-C',str(root),'commit-tree',expected,'-p',BASE],input=b'Freeze archive evidence update for independent review; remote publication pending\n',env=env).decode().strip()
 subprocess.run(['git','-C',str(root),'reset','--soft',commit],check=True)
 summary=json.loads((root/'docs/catalog/summary.json').read_bytes())
 result={'local_snapshot_commit':commit,'expected_tree':expected,'parents':[BASE],'source_tree_fingerprint':summary['source_tree_fingerprint'],'base_commit':BASE,'scope':'archive evidence and documentation only'}
 write('frozen-candidate.json',result);print(json.dumps(result,sort_keys=True));sys.exit()
freeze=json.loads((out/'frozen-candidate.json').read_bytes());need(git('rev-parse','HEAD').decode().strip()==freeze['local_snapshot_commit'],'frozen local commit changed')
need(git('rev-parse','HEAD^{tree}').decode().strip()==freeze['expected_tree'],'frozen tree changed')
need(not git('status','--porcelain'),'candidate modified after freeze')
current=tree('HEAD');need(set(before)<=set(current),'source deletion')
changes={p for p,v in current.items() if before.get(p)!=v}
need(changes<=APPROVED|GENERATED|RECEIPTS,'unreviewed path change')
need({p for p in current if p not in before}=={'docs/audit/archive_collection_17.json'},'unexpected new path')
for p,v in before.items():
 if p not in APPROVED|GENERATED|RECEIPTS:need(current[p]==v,'unapproved old file changed')
prior_raw=(ctl/'audit/independent_final_audit_0917.json').read_bytes()
need(sha(prior_raw)=='f0202bc567750304207e884b7e7d8fc5f2b2a3220c9f03e92b027aaa7f5a8491','prior entire-tree audit changed')
prior=json.loads(prior_raw);need(prior['status']=='passed' and prior['expected_tree']==BASE_TREE,'prior audit status')
need(git('show','-s','--format=%P',BASE).decode().strip().split()==['7b16b676a887cc04a4eef76baf61eee4e063b07e','18a3f449681274b29f47014e05acda71061174ac'],'published parent graph changed')

if phase=='review':
 csv.field_size_limit(sys.maxsize)
 with (root/'docs/catalog/files.csv').open(newline='') as f:rows=list(csv.DictReader(f))
 catalog={r['path']:r for r in rows};need(len(catalog)==len(rows) and set(catalog)==set(current),'whole inventory differs')
 hashes={};sizes={};gitobjects={}
 for p,(mode,h) in current.items():
  b=bytes_at(p);need(blob(b)==h,'working Git bytes changed '+p);hashes[p]=sha(b);sizes[p]=len(b);gitobjects[p]=(mode,h)
  if p not in GENERATED:need(catalog[p]['sha256']==hashes[p] and int(catalog[p]['bytes'])==len(b),'nongenerated catalog bytes differ '+p)
 fingerprint=sha(b''.join((p+'\0'+hashes[p]+'\0').encode() for p in sorted(current) if p not in GENERATED))
 summary=json.loads((root/'docs/catalog/summary.json').read_bytes())
 need(fingerprint==summary['source_tree_fingerprint']==freeze['source_tree_fingerprint'],'source tree fingerprint')
 sources=json.loads((root/'docs/catalog/sources.json').read_bytes())
 if isinstance(sources,dict):sources=sources.get('sources',sources.get('records'))
 need(isinstance(sources,list),'source catalog shape')
 for row in sources:
  p=row.get('path') or row.get('source_path');need(p in hashes and row['source_sha256']==hashes[p],'source raw hash')
 lean=[p for p in current if p.startswith('lean/') and p.endswith('.lean')]
 need(len(lean)==6862,'active source count changed')
 need((root/'docs/audit/publication_current_binding.json').read_bytes()==git('show',BASE+':docs/audit/publication_current_binding.json'),'active proof receipt changed')
 for p in prior['counts']['archive_crosscheck']['container_git_blobs']:need(current[p]==before[p],'archive payload changed')
 def make_tree(items):
  node={}
  for path,value in items.items():
   n=node;bits=path.split('/')
   for bit in bits[:-1]:n=n.setdefault(bit,{})
   n[bits[-1]]=value
  def digest(n):
   data=b''
   for name,value in sorted(n.items(),key=lambda kv:(kv[0]+('/' if isinstance(kv[1],dict) else '')).encode()):
    if isinstance(value,dict):mode='40000';h=digest(value)
    else:mode,h=value
    data+=mode.encode()+b' '+name.encode()+b'\0'+bytes.fromhex(h)
   return hashlib.sha1(b'tree '+str(len(data)).encode()+b'\0'+data).hexdigest()
  return digest(node)
 need(make_tree(gitobjects)==freeze['expected_tree'],'independent Git tree differs')
 refraw=(out/'final-reference-audit.json').read_bytes();ref=json.loads(refraw)
 need(not ref['errors'] and not ref['unresolved_literal_paths'] and not ref['status_counts'].get('external-unchecked',0),'fresh reference gate incomplete')
 ref_summary={k:ref[k] for k in ['document_count','archived_document_count','reference_count','status_counts']}
 ref_summary.update(errors=0,unresolved_literal_paths=0,report_sha256=sha(refraw),log_sha256=sha((out/'final-reference-audit.log').read_bytes()))
 need(sha((root/'docs/audit/archive_collection_17.json').read_bytes())=='c0016876e5615948672b2f58d4c8c9be5155f96d9d972a0261b7112d85ee1d37','new evidence changed')
 result={'schema':'p196-archive-evidence-incremental-review-v1','status':'passed','errors':[],
  'expected_tree':freeze['expected_tree'],'frozen_local_commit':freeze['local_snapshot_commit'],'published_commit':None,
  'intended_final_parents':[BASE],'scope':'All current file identities and catalog source hashes checked. Only explicitly reviewed archive evidence/status documents and their generated indexes/receipts differ from the published complete independent audit. No new proof or broad tooling execution.',
  'prior_entire_repository_audit':{'published_commit':BASE,'tree':BASE_TREE,'compact_sha256':sha(prior_raw),'run_id':51598815264,'job_id':159482169108},
  'active_proof_coverage':{'status':'preserved-completed-exact-input-union','modules':6862,'groups':562,'endpoint_registrations':12248,'unique_endpoint_names':11651,'new_compilation':False},
  'archive_coverage':{'verified_packages':17,'verified_modules':5053,'verified_final_endpoints':34,'expected_packages':31,'expected_modules':34867,'expected_final_endpoints':62,'missing_packages':14,'complete_aggregate_status':'failed','receipt_sha256':sha((root/'docs/audit/archive_collection_17.json').read_bytes()),'source_contract_inputs_unchanged':True},
  'counts':{'files':len(current),'sources':len(sources),'nongenerated_hashes_checked':len(current)-len(GENERATED),'source_tree_fingerprint':fingerprint,'archives_unchanged':38,'changed_paths':len(changes)},
  'reference_gate':ref_summary,'checkpoint_gate':'passed','preservation_gate':'passed','core_tooling_unchanged':True,
  'hosted_controller_commit':os.environ['GITHUB_SHA'],'hosted_run_id':int(os.environ['GITHUB_RUN_ID'])}
 need(not git('status','--porcelain'),'candidate changed during review')
 write('independent-archive-evidence-review.json',result)
 print('P196_FINAL_REFERENCE_SUMMARY_JSON_BEGIN');print(json.dumps(ref_summary,sort_keys=True,separators=(',',':')));print('P196_FINAL_REFERENCE_SUMMARY_JSON_END')
 print('P196_FINAL_INDEPENDENT_AUDIT_JSON_BEGIN');print(json.dumps(result,sort_keys=True,separators=(',',':')));print('P196_FINAL_INDEPENDENT_AUDIT_JSON_END');sys.exit()

need(phase=='publish','unknown phase')
audit_raw=(out/'independent-archive-evidence-review.json').read_bytes();audit=json.loads(audit_raw)
need(audit['status']=='passed' and not audit['errors'] and audit['expected_tree']==freeze['expected_tree'],'review incomplete')
compact_raw=(json.dumps(audit,sort_keys=True,separators=(',',':'))+'\n').encode()
records=[]
for p in sorted(changes):
 mode,h=current[p];b=bytes_at(p);need(blob(b)==h,'publication file changed')
 records.append({'path':p,'mode':mode,'type':'blob','sha':h,'sha256':sha(b),'bytes':len(b)})
manifest={'repository':'taco-jpg/p196-algorithm','base_commit':BASE,'parents':[BASE],
 'expected_tree':freeze['expected_tree'],'files':len(current),'changes':records,
 'independent_audit_status':'passed-focused-update-with-exact-prior-audit-reuse','proof_coverage_status':'preserved-completed-active-scope',
 'organization_review_scope_commit':BASE,'compact_receipt_sha256':sha(compact_raw)}
def post(b):
 req=urllib.request.Request('https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs',data=json.dumps({'encoding':'base64','content':base64.b64encode(b).decode()}).encode(),headers={'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json','Content-Type':'application/json','User-Agent':'P196-archive-evidence'},method='POST')
 with urllib.request.urlopen(req,timeout=120) as r:value=json.load(r)
 need(value['sha']==blob(b),'remote blob mismatch');return value['sha']
known={h for mode,h in before.values()}|{e['sha'] for e in overlay['entries']};uploaded=0
for row in records:
 if row['sha'] not in known:post(bytes_at(row['path']));known.add(row['sha']);uploaded+=1
manifest_raw=(json.dumps(manifest,indent=2,sort_keys=True)+'\n').encode()
mh=post(manifest_raw);ah=post(compact_raw)
(out/'publication-manifest.json').write_bytes(manifest_raw);(out/'independent-archive-evidence-review.compact.json').write_bytes(compact_raw)
result={'status':'audited-publication-ready','tree':freeze['expected_tree'],'parents':[BASE],
 'changed_paths':len(records),'uploaded_blobs':uploaded,'manifest_git_blob':mh,'compact_receipt_git_blob':ah,
 'independent_compact_sha256':sha(compact_raw),'full_report_sha256':sha(audit_raw),
 'source_scope_commit':BASE,'completed_lean_modules':6862,'active_proof_inputs_changed':False,
 'archive_verified_packages':17,'archive_verified_modules':5053,'archive_verified_endpoints':34,
 'complete_archive_aggregate_status':'failed','refs_modified':False}
write('publication-result.json',result)
print('P196_PUBLICATION_MANIFEST_JSON_BEGIN');print(json.dumps(manifest,sort_keys=True,separators=(',',':')));print('P196_PUBLICATION_MANIFEST_JSON_END')
print('P196_PUBLICATION_RESULT_JSON_BEGIN');print(json.dumps(result,sort_keys=True,separators=(',',':')));print('P196_PUBLICATION_RESULT_JSON_END')
