from pathlib import Path
import json, hashlib, zipfile, copy, os
root=Path('/tmp/p196_publication_queue22_recovery')
plan=json.loads((root/'PACKAGE_PLAN.json').read_text())
outdir=root/'new';outdir.mkdir(parents=True,exist_ok=True)
old=plan['previous']
for x in old.values():
 p=Path(x['path']);assert p.stat().st_size==x['bytes'];assert hashlib.sha256(p.read_bytes()).hexdigest()==x['sha256']
oldj=Path(old['ledger_json']['path']).read_bytes();oldm=Path(old['ledger_markdown']['path']).read_bytes();j=json.loads(oldj);oldobj=json.loads(oldj)
j['revision']=29
j['revision29_client_date']='2026-12-23'
j['revision29_scope']=plan['scope']
j['current_owned_publication_checkpoint_v29']=plan['checkpoint']
j['revision29_precedence']='Revision29 records supersede earlier current-status observations only for the explicitly listed owned work. Every old record remains historical; newer exact root live and later actual gate evidence take precedence.'
for k,v in oldobj.items():
 if k!='revision':assert j[k]==v,k
jb=(json.dumps(j,ensure_ascii=False,indent=2)+'\n').encode();mb=oldm+plan['markdown_appendix'].encode()
assert mb.startswith(oldm)
jn=outdir/'P196_Current_Claim_Ledger_2026-12-23.json';mn=outdir/'P196_Current_Claim_Ledger_2026-12-23.md';jn.write_bytes(jb);mn.write_bytes(mb)
add={}
for item in plan['new_files']:
 p=Path(item['local_path']);b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==item['sha256'],str(p);add[item['archive_path']]=b
prefix='publication_checkpoint22/'
add[prefix+'history/P196_Current_Claim_Ledger_v28.json']=oldj
add[prefix+'history/P196_Current_Claim_Ledger_v28.md']=oldm
add[prefix+'P196_Current_Claim_Ledger_v29.json']=jb
add[prefix+'P196_Current_Claim_Ledger_v29.md']=mb
add[prefix+'PACKAGE_PLAN.json']=(root/'PACKAGE_PLAN.json').read_bytes()
add[prefix+'BUILD_QUEUE_V22.py']=Path(__file__).read_bytes()
index={'schema':'p196-publication-queue22-new-payloads-v1','entries':[{'path':n,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()} for n,b in sorted(add.items())]}
add[prefix+'NEW_PAYLOAD_SHA256.json']=(json.dumps(index,indent=2)+'\n').encode()
qn=outdir/'P196_Publication_Queue_2026-12-23.zip';oldhash={}
with zipfile.ZipFile(old['queue']['path']) as zi,zipfile.ZipFile(qn,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as zo:
 assert len(zi.namelist())==len(set(zi.namelist()))
 for entry in zi.infolist():
  b=zi.read(entry);oldhash[entry.filename]=hashlib.sha256(b).hexdigest();assert entry.filename not in add
  zo.writestr(copy.copy(entry),b)
 for n,b in sorted(add.items()):
  z=zipfile.ZipInfo(n,(2026,12,23,0,0,0));z.compress_type=zipfile.ZIP_DEFLATED;z.external_attr=0o644<<16;zo.writestr(z,b)
with zipfile.ZipFile(qn) as z:
 assert z.testzip() is None
 assert len(z.namelist())==len(set(z.namelist()))==len(oldhash)+len(add)
 for n,h in oldhash.items():assert hashlib.sha256(z.read(n)).hexdigest()==h,n
 for n,b in add.items():assert z.read(n)==b,n
result={'schema':'p196-queue22-ledger29-preparation-v1','status':'ALL_OLD_AND_NEW_PAYLOAD_BYTES_VERIFIED','prior_queue_members':len(oldhash),'new_entries':len(add),'total_queue_members':len(oldhash)+len(add),'old_ledger_json_preserved_exactly':True,'old_ledger_markdown_preserved_verbatim':True,'old_json_fields_unchanged_except_revision_indicator':True,'files':{p.name:{'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'bytes':p.stat().st_size} for p in [qn,jn,mn]},'package_plan_sha256':hashlib.sha256((root/'PACKAGE_PLAN.json').read_bytes()).hexdigest(),'compiler_or_query_repeated':False}
(root/'PACKAGE_PREPARATION.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
