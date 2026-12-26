import pathlib,hashlib,json,zipfile,stat
root=pathlib.Path('/workspace/scratch/ab208c869d0b')
run=root/'research_cache/actual20_r2_local/build_v1/native-attempt-1'
archive=root/'original_artifacts/P196_ActualPairedTwenty_R2_Local_Original.zip'
assert not archive.exists()
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+bytes([0])+b).hexdigest()}
paths=sorted(x for x in run.rglob('*') if x.is_file())
assert all(not x.is_symlink() for x in run.rglob('*'))
files={}; bodies={}
for p in paths:
 name='native-attempt-1/'+p.relative_to(run).as_posix()
 b=p.read_bytes();files[name]=pin(b);bodies[name]=b
activation=(root/'recovery/actual20_r2_activation.json').read_bytes()
files['ROOT_ACTIVATION.json']=pin(activation);bodies['ROOT_ACTIVATION.json']=activation
result=json.loads((run/'result.json').read_bytes())
assert result['status']=='FAILED' and result['native_processes']==16 and len(result['accepted_modules'])==5
assert all(x['native_processes']==3 for x in result['accepted_modules'])
inv={'schema':'p196-local-original-complete-file-inventory-v1','root_activation':'928dbf8db34e8013b393868d03d1d9775c940b18','scope':'Unmodified actual local output, all files, plus exact pre-execution authority','original_status':result['status'],'native_processes':16,'completed_modules':5,'root_admission':'PENDING_INDEPENDENT_REVIEW','files':files,'self_excluded':True}
bodies['ORIGINAL_FILE_INVENTORY.json']=(json.dumps(inv,indent=2)+chr(10)).encode()
with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
 for name,b in sorted(bodies.items()):
  info=zipfile.ZipInfo(name,(1980,1,1,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=(stat.S_IFREG|0o644)<<16;z.writestr(info,b)
with zipfile.ZipFile(archive) as z:
 assert set(z.namelist())==set(bodies)
 for name,b in bodies.items():assert z.read(name)==b
for p in paths:assert pin(p.read_bytes())==files['native-attempt-1/'+p.relative_to(run).as_posix()]
report={'schema':'p196-local-original-archive-custody-v1','archive':{'path':str(archive),**pin(archive.read_bytes())},'members':len(bodies),'original_files':len(paths),'inventory':pin(bodies['ORIGINAL_FILE_INVENTORY.json']),'original_source_identity':'Root-owned local execution, not a GitHub run','native_processes':16,'completed_modules':5,'root_admission':'PENDING_INDEPENDENT_REVIEW','all_members_exact_crc_and_hash':True,'all_original_output_files_unchanged_after_archival':True,'provider_original_requests':0}
(root/'recovery/actual20_r2_local_archive_receipt.json').write_text(json.dumps(report,indent=2)+chr(10))
(root/'recovery/actual20_r2_original_inventory.json').write_bytes(bodies['ORIGINAL_FILE_INVENTORY.json'])
print(json.dumps(report))
