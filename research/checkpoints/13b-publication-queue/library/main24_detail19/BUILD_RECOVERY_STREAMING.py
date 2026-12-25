import sys,json,pathlib,hashlib,zipfile,copy,os
root=pathlib.Path('/dev/shm/p196_main24_detail19_core03')
plan=json.loads((root/'PACKAGE_PLAN_STREAMING.json').read_text())
def H(b):return hashlib.sha256(b).hexdigest()
def fh(p):
 h=hashlib.sha256()
 with open(p,'rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def dump(v):return (json.dumps(v,ensure_ascii=False,indent=2)+'\n').encode()
def save(n,v):(root/n).write_bytes(dump(v))
def checkfile(p,pin):assert pathlib.Path(p).stat().st_size==pin['bytes'] and fh(p)==pin['sha256'],str(p)
out=root/'output';out.mkdir(exist_ok=True)
old_main=pathlib.Path(plan['old_main']['path']);old_detail=pathlib.Path(plan['old_detail']['path'])
main=out/old_main.name;detail=out/old_detail.name
phase=sys.argv[1]
if phase=='detail':
 for p,x in [(old_main,plan['old_main']),(old_detail,plan['old_detail'])]:
  checkfile(p,x);assert os.getxattr(p,'user.library-file-id').decode()==x['library_file_id'];assert os.getxattr(p,'user.library-file-version').decode()==str(x['version'])
 with old_detail.open(encoding='utf-8') as f:d=json.load(f)
 assert len(d['exact_recovery_files'])==325
 oldpins={p:{'sha256':r['sha256'],'bytes':r['bytes']} for p,r in d['exact_recovery_files'].items()}
 for p,r in d['exact_recovery_files'].items():assert H(r['utf8_text'].encode())==r['sha256']
 save('OLD_DETAIL_RECORD_PINS.json',oldpins)
 d['historical_detail_v18_metadata']={k:copy.deepcopy(d[k]) for k in ['schema','owner','status','current','instruction'] if k in d}
 d['historical_detail_v18_original_bytes']={'library_file_id':plan['old_detail']['library_file_id'],'version':18,'sha256':plan['old_detail']['sha256'],'bytes':plan['old_detail']['bytes'],'preserved_exact_in_constructor_archive_member':plan['prior_detail_exact_member'],'constructor_library_file_id':plan['old_main']['library_file_id'],'constructor_version':24}
 d['schema']='p196-exact-cap-continuation-detail-v19-core03';d['owner']='13b237540e65/root';d['status']='ACTIVE_CORE03_V16_APPEND_ONLY_RECOVERY_CURRENT_LIVE_TAKES_PRECEDENCE';d['current']=plan['snapshot']
 for x in plan['files']:
  checkfile(x['source_path'],x);r={'sha256':x['sha256'],'bytes':x['bytes'],'utf8_text':pathlib.Path(x['source_path']).read_text()}
  if x['record_path'] in d['exact_recovery_files']:assert d['exact_recovery_files'][x['record_path']]==r
  else:d['exact_recovery_files'][x['record_path']]=r
 d['accepted_artifact_packages_core03_v16']={x['archive_path']:{k:v for k,v in x.items() if k not in ['path','archive_path']} for x in plan['packages']+[plan['failed_artifact']]}
 d['instruction']='Restore retained exact parent layers then all26 core03 values. Actual application establishes activation. Complete current checkpoint a42e8d3d and exact base/delta preserve subsequent31 decisions. Newer exact live8025353721 wins. Every old cursor field, counter, alternative, region and accepted application remains. Never repeat completed queries, proof gates or controls. StrictEven and OddNine are accepted but outside core03; Head8 first gate failed. All325 old detail records and exact old detail bytes are retained. P196 unresolved.'
 for p,pin in oldpins.items():assert d['exact_recovery_files'][p]['sha256']==pin['sha256'] and d['exact_recovery_files'][p]['bytes']==pin['bytes']
 with detail.open('w',encoding='utf-8') as f:json.dump(d,f,ensure_ascii=False,indent=2);f.write('\n')
 r={'phase':'DETAIL_WRITTEN','file':str(detail),'bytes':detail.stat().st_size,'sha256':fh(detail),'records':len(d['exact_recovery_files']),'old_records_retained':325};save('DETAIL_PREPARATION.json',r);print(json.dumps(r))
elif phase=='archive':
 for x in plan['packages']+[plan['failed_artifact']]:checkfile(x['path'],x)
 oldhash={};added=[]
 def pipe(src,dst):
  h=hashlib.sha256()
  for b in iter(lambda:src.read(1048576),b''):dst.write(b);h.update(b)
  return h.hexdigest()
 with zipfile.ZipFile(old_main) as zi,zipfile.ZipFile(main,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6,allowZip64=True) as zo:
  assert len(zi.namelist())==1116
  for info in zi.infolist():
   with zi.open(info) as src,zo.open(copy.copy(info),'w',force_zip64=True) as dst:oldhash[info.filename]=pipe(src,dst)
  def addfile(name,path):
   assert name not in oldhash and name not in added
   with open(path,'rb') as src,zo.open(name,'w',force_zip64=True) as dst:pipe(src,dst)
   added.append(name)
  def addbytes(name,b):
   assert name not in oldhash and name not in added
   zo.writestr(name,b);added.append(name)
  for x in plan['files']:addfile(x['archive_path'],x['source_path'])
  for x in plan['packages']+[plan['failed_artifact']]:addfile(x['archive_path'],x['path'])
  addfile(plan['prior_detail_exact_member'],old_detail)
  addbytes('LATEST_MAIN_V24.json',dump(plan['snapshot']))
  addbytes('recovery_core03_v16/README.txt',b'Current pointer LATEST_MAIN_V24.json. Complete active core03 runtime, all4 controls, full current checkpoint and exact base/delta retained. Captured128443/128199 is historical to newer live8025353721. All1116 old members and325 detail records remain exact. No query/compiler/model/control repeat. P196 unresolved.\n')
  addbytes('recovery_core03_v16/SOURCE_PINS.json',dump({x['record_path']:{'sha256':x['sha256'],'bytes':x['bytes']} for x in plan['files']}))
  addbytes('recovery_core03_v16/VERIFIED_PACKAGE_PINS.json',dump({x['archive_path']:{k:v for k,v in x.items() if k not in ['path','archive_path']} for x in plan['packages']+[plan['failed_artifact']]}))
  addfile('recovery_core03_v16/packaging/PACKAGE_PLAN.json',root/'PACKAGE_PLAN_STREAMING.json')
  addfile('recovery_core03_v16/packaging/BUILD_RECOVERY_STREAMING.py',root/'BUILD_RECOVERY_STREAMING.py')
  addfile('recovery_core03_v16/packaging/attempt01/BUILD_RECOVERY.py',root/'attempts/Packaging01/BUILD_RECOVERY.py')
  addfile('recovery_core03_v16/packaging/attempt01/PACKAGE_PLAN.json',root/'attempts/Packaging01/PACKAGE_PLAN.json')
 save('OLD_ARCHIVE_MEMBER_PINS.json',oldhash)
 with zipfile.ZipFile(main) as z:
  assert len(z.namelist())==1116+len(added) and len(set(z.namelist()))==len(z.namelist())
  expected=dict(oldhash);expected.update({x['archive_path']:x['sha256'] for x in plan['files']+plan['packages']+[plan['failed_artifact']]});expected[plan['prior_detail_exact_member']]=plan['old_detail']['sha256']
  for p,h in expected.items():
   a=hashlib.sha256()
   with z.open(p) as f:
    for b in iter(lambda:f.read(1048576),b''):a.update(b)
   assert a.hexdigest()==h,p
  count=len(z.namelist())
 r={'phase':'ARCHIVE_STREAMED_AND_VERIFIED','file':str(main),'bytes':main.stat().st_size,'sha256':fh(main),'members':count,'old_members_retained':1116,'new_members':len(added)};save('MAIN_PREPARATION.json',r);print(json.dumps(r))
elif phase=='verifydetail':
 with detail.open(encoding='utf-8') as f:d=json.load(f)
 oldpins=json.loads((root/'OLD_DETAIL_RECORD_PINS.json').read_text())
 for p,x in oldpins.items():
  r=d['exact_recovery_files'][p];assert r['sha256']==x['sha256'] and r['bytes']==x['bytes'] and H(r['utf8_text'].encode())==x['sha256'],p
 for x in plan['files']:
  r=d['exact_recovery_files'][x['record_path']];assert r['sha256']==x['sha256'] and H(r['utf8_text'].encode())==x['sha256'] and len(r['utf8_text'].encode())==x['bytes']
 assert d['current']==plan['snapshot']
 r={'phase':'DETAIL_INDEPENDENT_BYTE_READBACK_PASS','sha256':fh(detail),'bytes':detail.stat().st_size,'old_records':325,'new_records':len(plan['files']),'all_records':len(d['exact_recovery_files'])};save('DETAIL_READBACK.json',r);print(json.dumps(r))
else:raise RuntimeError('unknown phase')
