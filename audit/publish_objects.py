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
need(audit['published_commit'] is None and audit['frozen_local_commit']==freeze['local_snapshot_commit'],'local snapshot incorrectly labelled published')
counts=audit['counts'];need((counts['lean'],counts['groups'],counts['endpoint_registrations'],counts['unique_endpoints'])==(6815,549,12138,11541),'proof scope differs')
refraw=(out/'final-reference-audit.json').read_bytes();ref=json.loads(refraw);need(not ref['errors'] and not ref['unresolved_literal_paths'],'reference gate incomplete')
ref_summary={key:ref[key] for key in ['document_count','archived_document_count','reference_count','status_counts']}
ref_summary.update(errors=0,unresolved_literal_paths=0,report_sha256=sha(refraw),report_bytes=len(refraw),log_sha256=sha((out/'final-reference-audit.log').read_bytes()))
rulesraw=(out/'source-rules.json').read_bytes();rules=json.loads(rulesraw)
need(rules['status']=='passed' and rules['mode']=='rules-only' and rules['phases']['rules']['status']=='passed','source gate incomplete')
compact=dict(audit);compact.update(expected_tree=freeze['expected_tree'],intended_final_parents=freeze['parents'],full_report_sha256=sha(raw),full_report_bytes=len(raw),reference_gate=ref_summary,hosted_run_id=int(os.environ['GITHUB_RUN_ID']),hosted_controller_commit=os.environ['GITHUB_SHA'],organization_review_scope_commit=freeze['organization_review_scope_commit'],proof_coverage_status='passed',source_rules_report_sha256=sha(rulesraw),tooling_log_sha256=sha((out/'tooling.log').read_bytes()))
prior_audit_raw=(controller/'audit/independent_final_audit_06cb.json').read_bytes()
need(sha(prior_audit_raw)=='7ca6538d5afb93dc5c6645790ba99a4d5f8e48093d4fa40bda8e50ce3a3a2c30','prior compact audit changed')
normalizations=json.loads(prior_audit_raw)['archive_helper_eof_normalizations']
need(len(normalizations)==3 and all(n['ast_equivalent'] and n['removed_bytes']==1 and sha((root/n['path']).read_bytes())==n['after_sha256'] for n in normalizations),'EOF normalization evidence differs')
compact['archive_helper_eof_normalizations']=normalizations
compact['archive_helper_normalization_evidence_commit']='06cb407aabc0d84d11b574b14bdc66c34f7188d5'
reuse=json.loads((out/'tooling-reuse.json').read_text())
need(reuse['status']=='passed-exact-input-reuse' and reuse['tests_passed']==147 and reuse['new_test_execution'] is False and reuse['tooling_log_sha256']==compact['tooling_log_sha256'],'tooling reuse record differs')
compact['tooling_evidence_reuse']={k:v for k,v in reuse.items() if k!='tooling_git_blobs'}
compact_raw=(json.dumps(compact,sort_keys=True,separators=(',',':'))+'\n').encode();(out/'independent-final-audit.compact.json').write_bytes(compact_raw)
print('P196_FINAL_REFERENCE_SUMMARY_JSON_BEGIN');print(json.dumps(ref_summary,sort_keys=True,separators=(',',':')));print('P196_FINAL_REFERENCE_SUMMARY_JSON_END')
print('P196_FINAL_INDEPENDENT_AUDIT_JSON_BEGIN');print(compact_raw.decode(),end='');print('P196_FINAL_INDEPENDENT_AUDIT_JSON_END')
parents=freeze['parents'];before=tree(parents[0]);current=tree('HEAD')
need(set(before)<=set(current),'integration deleted a current research file')
changes=[{'path':p,'mode':mode,'type':'blob','sha':h} for p,(mode,h) in sorted(current.items()) if before.get(p)!=(mode,h)]
known={h for mode,h in before.values()}|{h for mode,h in tree(parents[1]).values()}|{e['sha'] for e in json.loads((controller/'audit/overlay.json').read_text())['entries']}
records=[]
for entry in changes:
 rawfile=(root/entry['path']).read_bytes()
 need(hashlib.sha1(b'blob '+str(len(rawfile)).encode()+b'\0'+rawfile).hexdigest()==entry['sha'],'publication byte identity changed')
 records.append(dict(entry,bytes=len(rawfile),sha256=sha(rawfile)))
manifest={'repository':'taco-jpg/p196-algorithm','base_commit':parents[0],'parents':parents,'expected_tree':freeze['expected_tree'],'files':len(current),'changes':records,'independent_audit_status':'passed','proof_coverage_status':'passed','organization_review_scope_commit':freeze['organization_review_scope_commit'],'compact_receipt_sha256':sha(compact_raw)}
(out/'publication-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
def post(path,value):
 need(path=='git/blobs','only immutable blob uploads are permitted')
 request=urllib.request.Request('https://api.github.com/repos/taco-jpg/p196-algorithm/'+path,data=json.dumps(value).encode(),headers={'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json','Content-Type':'application/json','User-Agent':'P196-audited-object-publication'},method='POST')
 with urllib.request.urlopen(request,timeout=120) as response:return json.load(response)
try:
 uploaded=0
 for entry in changes:
  if entry['sha'] in known:continue
  value=post('git/blobs',{'encoding':'base64','content':base64.b64encode((root/entry['path']).read_bytes()).decode()})
  need(value['sha']==entry['sha'],'remote Git blob differs')
  known.add(entry['sha']);uploaded+=1
 print('P196_PUBLICATION_MANIFEST_JSON_BEGIN');print(json.dumps(manifest,sort_keys=True,separators=(',',':')));print('P196_PUBLICATION_MANIFEST_JSON_END')
 manifest_raw=(json.dumps(manifest,indent=2)+'\n').encode()
 manifest_object=post('git/blobs',{'encoding':'base64','content':base64.b64encode(manifest_raw).decode()})
 compact_object=post('git/blobs',{'encoding':'base64','content':base64.b64encode(compact_raw).decode()})
 for rawdata,value in [(manifest_raw,manifest_object),(compact_raw,compact_object)]:
  need(value['sha']==hashlib.sha1(b'blob '+str(len(rawdata)).encode()+b'\0'+rawdata).hexdigest(),'receipt Git blob identity differs')
 result={'status':'audited-publication-ready','organization_review_scope_commit':freeze['organization_review_scope_commit'],'tree':freeze['expected_tree'],'parents':parents,'changed_paths':len(changes),'uploaded_blobs':uploaded,'manifest_git_blob':manifest_object['sha'],'compact_receipt_git_blob':compact_object['sha'],'independent_compact_sha256':sha(compact_raw),'full_report_sha256':sha((out/'independent-final-audit.json').read_bytes()),'reference_report_sha256':sha(refraw),'proof_coverage_status':'passed','completed_lean_modules':6815,'pending_lean_modules':0,'refs_modified':False}
 (out/'publication-result.json').write_text(json.dumps(result,indent=2)+'\n')
 print('P196_PUBLICATION_RESULT_JSON_BEGIN');print(json.dumps(result,sort_keys=True));print('P196_PUBLICATION_RESULT_JSON_END')
except Exception as error:
 with zipfile.ZipFile(out/'publication-payload.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
  z.writestr('publication-manifest.json',json.dumps(manifest,indent=2)+'\n');z.writestr('independent-final-audit.compact.json',compact_raw)
  for entry in changes:z.write(root/entry['path'],'payload/'+entry['path'])
 failure={'status':'audited-tree-ready-blob-upload-failed','error_type':type(error).__name__,'error':str(error),'expected_tree':freeze['expected_tree'],'parents':parents,'payload_sha256':sha((out/'publication-payload.zip').read_bytes()),'refs_modified':False}
 (out/'publication-result.json').write_text(json.dumps(failure,indent=2)+'\n');print(json.dumps(failure,sort_keys=True));raise
