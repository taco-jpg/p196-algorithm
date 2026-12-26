import pathlib,zipfile,hashlib,json,stat,re
root=pathlib.Path('/workspace/scratch/ab208c869d0b')
arc=root/'original_artifacts/P196_MirroredBoundarySix_51998370287_Original.zip'
out=root/'original_artifacts/generic_six_original_full'
expected=json.loads((root/'recovery/generic_six_expected_payload.json').read_bytes())
raw=arc.read_bytes()
assert len(raw)==22757256 and hashlib.sha256(raw).hexdigest()=='97db9671d931a43cf43fc01fe18788bff53c719752ef2878614b3107d218ccd0'
assert not out.exists()
out.mkdir()
rows={}
with zipfile.ZipFile(arc) as z:
 names=z.namelist();assert len(names)==len(set(names))
 for info in z.infolist():
  p=pathlib.PurePosixPath(info.filename)
  assert p.is_absolute()==False and '..' not in p.parts and '\\\\' not in info.filename
  assert not stat.S_ISLNK(info.external_attr >> 16)
  if info.is_dir():
   (out/p).mkdir(parents=True,exist_ok=True);continue
  b=z.read(info);pin={'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\\0'+b).hexdigest()}
  rows[info.filename]=pin
  q=out/p;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
 for name,pin in expected.items():assert rows[name]==pin,name
run=out/'r91-mirrored-boundary-six-run'
result=json.loads((run/'result.json').read_bytes())
failure=result.get('failed_module');logs={}
for p in run.glob('modules/*/evidence/*.log'):
 if p.name in ['compile.log','replay.log','audit.log']:
  txt=p.read_text();lines=txt.splitlines();errs=[{'line':i+1,'text':line} for i,line in enumerate(lines) if 'error:' in line or 'error(' in line]
  logs[p.relative_to(out).as_posix()]={'pin':rows[p.relative_to(out).as_posix()],'errors':errs,'head':txt[:2000],'tail':txt[-1000:]}
report={'schema':'p196-root-fixed-six-complete-original-archive-binding-v1','status':'ALL281_MEMBERS_AND116_FROZEN_PAYLOAD_FILES_BOUND','archive':{'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()},'run':51998370287,'job':160772481950,'attempt':1,'head':'3ccbb1bcde18e4499ccf029fd40a680c3660dcbf','member_count':len(names),'files':rows,'frozen_candidate_files':len(expected),'all_paths_safe':True,'crc_and_all_member_pins_verified':True,'original_result':result,'original_stage_logs':logs,'new_native_calls':0,'provider_reacquisitions':0}
dest=root/'recovery/generic_six_full_archive_binding.json';dest.write_text(json.dumps(report,indent=2)+'\\n')
print(json.dumps({'report':str(dest),'members':len(names),'frozen_payload':len(expected),'status':result.get('status'),'failed_module':failure,'native':result.get('native_processes'),'accepted':len(result.get('accepted_modules',[])),'logs':logs}))
