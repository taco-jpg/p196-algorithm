import json,hashlib,io,zipfile,urllib.request,stat,sys
from pathlib import Path,PurePosixPath
s=json.loads(sys.stdin.read());base=Path('/tmp/p196_publication_original_root_third_last_failed01');base.mkdir(parents=True,exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
def save(name,obj):
 p=base/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(obj,indent=2,ensure_ascii=False)+'\n');return sha(p.read_bytes())
assert not (base/'EXTRACTION_STARTED.json').exists(),'original archive pass already started; inspect existing bytes'
save('EXPECTED.json',{k:v for k,v in s.items() if k!='url'})
archive=base/s['file_name']
assert not archive.exists(),'original ZIP exists; inspect before any download'
with urllib.request.urlopen(s['url'],timeout=60) as r:raw=r.read(s['archive_bytes']+1)
assert len(raw)==s['archive_bytes'] and sha(raw)==s['archive_sha256']
archive.write_bytes(raw)
save('EXTRACTION_STARTED.json',{'artifact_id':s['artifact_id'],'archive_sha256':sha(raw),'archive_bytes':len(raw),'archive_pass':1})
original=base/'original';original.mkdir(exist_ok=True);members=[]
with zipfile.ZipFile(io.BytesIO(raw)) as z:
 infos=z.infolist();assert len({i.filename for i in infos})==len(infos);assert sum(i.file_size for i in infos)<35000000
 for i in infos:
  n=PurePosixPath(i.filename);assert not n.is_absolute() and '..' not in n.parts and not stat.S_ISLNK(i.external_attr>>16) and not i.is_dir()
  data=z.read(i);p=original/Path(*n.parts);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(data);members.append({'path':i.filename,'bytes':len(data),'sha256':sha(data)})
member_hash=save('MEMBER_SHA256.json',members)
save('EXTRACTION_COMPLETE.json',{'status':'PASS_ORIGINAL_ZIP_BYTES_AND_ALL_MEMBERS','archive_sha256':sha(raw),'archive_bytes':len(raw),'member_count':len(members),'member_inventory_sha256':member_hash,'download_count':1,'archive_pass_count':1})
report=json.loads((original/'verification.json').read_bytes());wrapper=json.loads((original/'wrapper_receipt.json').read_bytes());ic=json.loads((original/'input_check.json').read_bytes())
print(json.dumps({'path':str(base),'member_count':len(members),'member_inventory_sha256':member_hash,'non_source_members':[x for x in members if not x['path'].startswith('source/')],'input_check_keys':list(ic),'input_check_summary':{k:v for k,v in ic.items() if k not in ('modules','files')},'report_keys':list(report),'requested_modules':report.get('requested_build_modules'),'requested_audits':report.get('requested_audit_projects'),'kernel_replay':report['phases']['kernel_replay'],'audits':report.get('endpoint_audits'),'wrapper':wrapper}))
