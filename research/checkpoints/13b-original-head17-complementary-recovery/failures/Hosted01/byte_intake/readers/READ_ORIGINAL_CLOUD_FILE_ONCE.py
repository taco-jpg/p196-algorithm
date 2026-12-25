import sys,json,pathlib,hashlib,urllib.request,zipfile,io,os
os.umask(0o077)
x=json.load(sys.stdin)
base=pathlib.Path('/tmp/p196_publication_original_head17_complementary_failed01');base.mkdir(parents=True,exist_ok=True)
zpath=base/x['file_name']
assert not zpath.exists(),'Original archive already present; do not copy again'
with urllib.request.urlopen(x['download_url'],timeout=45) as r:data=r.read(10000001)
assert len(data)==x['archive_bytes'] and hashlib.sha256(data).hexdigest()==x['archive_sha256']
zpath.write_bytes(data)
original=base/'original';original.mkdir(exist_ok=True)
members=[];all_data={}
with zipfile.ZipFile(io.BytesIO(data)) as z:
 names=z.namelist();assert len(names)==len(set(names))
 for info in z.infolist():
  if info.is_dir():continue
  rel=pathlib.PurePosixPath(info.filename);assert not rel.is_absolute() and '..' not in rel.parts
  b=z.read(info);p=original/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
  digest=hashlib.sha256(b).hexdigest();assert hashlib.sha256(p.read_bytes()).hexdigest()==digest
  members.append({'path':info.filename,'bytes':len(b),'sha256':digest,'extracted_sha256':digest});all_data[info.filename]=b
sources=[]
for mod,v in x['source_closure'].items():
 path='source/'+v['path'];b=all_data[path];h=hashlib.sha256(b).hexdigest();assert h==v['sha256'],mod
 sources.append({'module':mod,'path':path,'sha256':h,'bytes':len(b)})
assert hashlib.sha256(all_data['inputs.json']).hexdigest()==x['input_sha256']
(base/'MEMBER_HASHES.json').write_text(json.dumps({'members':members},indent=2)+'\n')
(base/'SELECTED_SOURCE_PINS.json').write_text(json.dumps({'sources':sources},indent=2)+'\n')
ev=base/'original_evidence';ev.mkdir(exist_ok=True)
(ev/'job.log').write_text(x['joblog']);(ev/'artifact_api.json').write_text(json.dumps(x['artifact_api'],indent=2)+'\n');(ev/'job_status.json').write_text(json.dumps(x['job_status'],indent=2)+'\n')
intake={'schema':'p196-original-head17-complementary-failed-byte-intake-v1','status':'PASS_ACTUAL_FAILED_ARTIFACT_BYTES_NO_MATHEMATICAL_ACCEPTANCE','run_id':x['run_id'],'job_id':x['job_id'],'source_commit':x['head'],'artifact_id':x['artifact_id'],'file_id':x['file_id'],'archive_file_name':x['file_name'],'archive_sha256':x['archive_sha256'],'archive_bytes':len(data),'member_count':len(members),'source_count':len(sources),'selected_source_pins_exact':True,'all_original_and_extracted_bytes_match':True,'github_artifact_download_count':1,'cloud_file_to_native_copies':1,'full_archive_member_intake_passes':1,'new_compiler_or_query':0,'source_execution':False,'source_pins_sha256':hashlib.sha256((base/'SELECTED_SOURCE_PINS.json').read_bytes()).hexdigest(),'member_hashes_sha256':hashlib.sha256((base/'MEMBER_HASHES.json').read_bytes()).hexdigest(),'original_job_log_sha256':hashlib.sha256(x['joblog'].encode()).hexdigest(),'mathematical_acceptance':False}
(base/'ACTUAL_BYTE_INTAKE.json').write_text(json.dumps(intake,indent=2)+'\n')
shapes={n:list(json.loads(b).keys()) for n,b in all_data.items() if n in ['verification.json','wrapper_receipt.json','input_check.json']}
print(json.dumps({'base':str(base),'intake':intake,'non_source_files':[n for n in names if not n.startswith('source/')],'json_shapes':shapes}))
