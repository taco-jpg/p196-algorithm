#!/usr/bin/env python3
"""Create an audited Git commit object; never create or update a remote ref."""
import base64,hashlib,json,os,pathlib,subprocess,sys,urllib.request,zipfile
root=pathlib.Path(sys.argv[1]).resolve();out=pathlib.Path(sys.argv[2]).resolve();controller=pathlib.Path(sys.argv[3]).resolve()
def need(v,m):
 if not v:raise AssertionError(m)
def git(*args):return subprocess.check_output(['git','-C',str(root),*args])
def sha(raw):return hashlib.sha256(raw).hexdigest()
def tree(ref):
 result={}
 for row in git('ls-tree','-rz',ref).split(b'\0'):
  if row:
   meta,p=row.split(b'\t',1);mode,kind,h=meta.decode().split();need(kind=='blob','nonblob current file');result[p.decode()]=(mode,h)
 return result
freeze=json.loads((out/'frozen-candidate.json').read_text());raw=(out/'independent-final-audit.json').read_bytes();audit=json.loads(raw)
need(audit['status']=='passed' and not audit['errors'],'independent gate incomplete')
need(git('rev-parse','HEAD').decode().strip()==freeze['local_snapshot_commit'],'frozen local snapshot changed')
need(git('rev-parse','HEAD^{tree}').decode().strip()==freeze['expected_tree']==audit['counts']['expected_git_tree'],'audited tree differs')
need(not git('status','--porcelain'),'candidate changed after independent audit')
need(audit['counts']['source_tree_fingerprint']==freeze['source_tree_fingerprint'],'frozen source fingerprint differs')
counts=audit['counts'];need((counts['lean'],counts['groups'],counts['endpoint_registrations'],counts['unique_endpoints'])==(6769,537,11983,11386),'proof scope differs')
refraw=(out/'final-reference-audit.json').read_bytes();ref=json.loads(refraw);need(not ref['errors'] and not ref['unresolved_literal_paths'],'reference gate incomplete')
ref_summary={key:ref[key] for key in ['document_count','archived_document_count','reference_count','status_counts']}
ref_summary.update(errors=0,unresolved_literal_paths=0,report_sha256=sha(refraw),report_bytes=len(refraw),log_sha256=sha((out/'final-reference-audit.log').read_bytes()))
rulesraw=(out/'source-rules.json').read_bytes();rules=json.loads(rulesraw)
need(rules['status']=='passed' and rules['mode']=='rules-only' and rules['phases']['rules']['status']=='passed','source gate incomplete')
compact=dict(audit);compact.update(expected_tree=freeze['expected_tree'],intended_final_parents=freeze['parents'],full_report_sha256=sha(raw),full_report_bytes=len(raw),reference_gate=ref_summary,hosted_run_id=int(os.environ['GITHUB_RUN_ID']),hosted_controller_commit=os.environ['GITHUB_SHA'],source_rules_report_sha256=sha(rulesraw),tooling_log_sha256=sha((out/'tooling.log').read_bytes()))
compact_raw=(json.dumps(compact,sort_keys=True,separators=(',',':'))+'\n').encode();(out/'independent-final-audit.compact.json').write_bytes(compact_raw)
print('P196_FINAL_REFERENCE_SUMMARY_JSON_BEGIN');print(json.dumps(ref_summary,sort_keys=True,separators=(',',':')));print('P196_FINAL_REFERENCE_SUMMARY_JSON_END')
print('P196_FINAL_INDEPENDENT_AUDIT_JSON_BEGIN');print(compact_raw.decode(),end='');print('P196_FINAL_INDEPENDENT_AUDIT_JSON_END')
parents=freeze['parents'];before=tree(parents[0]);organization=tree(parents[1]);current=tree('HEAD')
need(set(before)<=set(current),'integration deleted a current research file')
changes=[{'path':p,'mode':mode,'type':'blob','sha':h} for p,(mode,h) in sorted(current.items()) if before.get(p)!=(mode,h)]
known={h for mode,h in before.values()}|{h for mode,h in organization.values()}|{e['sha'] for e in json.loads((controller/'audit/overlay.json').read_text())['entries']}
records=[]
for entry in changes:
 rawfile=(root/entry['path']).read_bytes()
 need(hashlib.sha1(b'blob '+str(len(rawfile)).encode()+b'\0'+rawfile).hexdigest()==entry['sha'],'publication byte identity changed')
 records.append(dict(entry,bytes=len(rawfile),sha256=sha(rawfile)))
manifest={'repository':'taco-jpg/p196-algorithm','base_commit':parents[0],'parents':parents,'expected_tree':freeze['expected_tree'],'files':len(current),'changes':records,'independent_audit_status':'passed','compact_receipt_sha256':sha(compact_raw)}
(out/'publication-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
def post(path,value):
 need(path in ('git/blobs','git/trees','git/commits'),'remote ref mutation is forbidden')
 request=urllib.request.Request('https://api.github.com/repos/taco-jpg/p196-algorithm/'+path,data=json.dumps(value).encode(),headers={'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json','Content-Type':'application/json','User-Agent':'P196-audited-object-publication'},method='POST')
 with urllib.request.urlopen(request,timeout=120) as response:return json.load(response)
try:
 uploaded=0
 for entry in changes:
  if entry['sha'] in known:continue
  value=post('git/blobs',{'encoding':'base64','content':base64.b64encode((root/entry['path']).read_bytes()).decode()})
  need(value['sha']==entry['sha'],'remote Git blob differs')
  known.add(entry['sha']);uploaded+=1
 base_tree=git('rev-parse',parents[0]+'^{tree}').decode().strip()
 remote_tree=post('git/trees',{'base_tree':base_tree,'tree':changes})
 need(remote_tree['sha']==freeze['expected_tree'],'remote tree does not match independent reconstruction')
 message='Organize the complete P196 research repository and preserve the verified current intake\n\nPreserve every research source from '+parents[0]+' and the independently audited organization snapshot '+parents[1]+'. Regenerate the single canonical catalog, status/backlog and reference/checkpoint ledgers. The current 6,769 active Lean modules are bound to completed source-compatible canonical verification; no duplicate full build is claimed. Historical archive compilation remains incomplete and is labelled separately. No unique failed or historical research is removed.\n\nThe complete tooling suite, source rules, uncached catalog, fresh references, checkpoints, preservation and independent whole-tree audit passed sequentially in hosted run '+os.environ['GITHUB_RUN_ID']+'. The exact audited tree is '+freeze['expected_tree']+'.\n\nIndependent audit receipt (compact JSON; outside the self-hashed tree):\n'+compact_raw.decode()
 commit=post('git/commits',{'message':message,'tree':freeze['expected_tree'],'parents':parents})
 need(commit['tree']['sha']==freeze['expected_tree'] and [p['sha'] for p in commit['parents']]==parents,'remote commit tree/parents differ')
 result={'status':'audited-commit-object-created','commit':commit['sha'],'tree':freeze['expected_tree'],'parents':parents,'changed_paths':len(changes),'uploaded_blobs':uploaded,'independent_compact_sha256':sha(compact_raw),'full_report_sha256':sha((out/'independent-final-audit.json').read_bytes()),'reference_report_sha256':sha(refraw),'refs_modified':False}
 (out/'publication-result.json').write_text(json.dumps(result,indent=2)+'\n')
 print('P196_PUBLICATION_RESULT_JSON_BEGIN');print(json.dumps(result,sort_keys=True));print('P196_PUBLICATION_RESULT_JSON_END')
except Exception as error:
 with zipfile.ZipFile(out/'publication-payload.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
  z.writestr('publication-manifest.json',json.dumps(manifest,indent=2)+'\n');z.writestr('independent-final-audit.compact.json',compact_raw)
  for entry in changes:z.write(root/entry['path'],'payload/'+entry['path'])
 failure={'status':'audited-tree-ready-object-publication-failed','error_type':type(error).__name__,'error':str(error),'expected_tree':freeze['expected_tree'],'parents':parents,'payload_sha256':sha((out/'publication-payload.zip').read_bytes()),'refs_modified':False}
 (out/'publication-result.json').write_text(json.dumps(failure,indent=2)+'\n');print(json.dumps(failure,sort_keys=True));raise
