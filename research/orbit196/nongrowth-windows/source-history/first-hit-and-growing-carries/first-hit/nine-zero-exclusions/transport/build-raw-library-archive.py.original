import hashlib,json,pathlib,stat,zipfile
root=pathlib.Path('/dev/shm/p196-orbit-ninezero-recovery161')
dest=root/'P196_CP161_NineZero5_Exact_Cache_Recovery.zip'
assert not dest.exists()
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
cfg=json.loads((root/'controls/configuration.json').read_bytes())
gate=json.loads((root/'cache-recovery001/result.json').read_bytes())
assert gate['status']=='PASS_EXACT_ORIGINAL_OBJECT_CACHE_RECOVERY_ZERO_NEW_MATH'
files={}
for r in cfg['parent_rows']+[{'module':cfg['candidate']['module'],'source':cfg['candidate']['source'],'object':cfg['candidate']['expected_original_object']}]:
 for kind,section,suffix in [('source','sources','.lean'),('object','lib','.olean')]:
  rel=section+'/'+r['module'].replace('.','/')+suffix
  p=root/'cache-recovery001'/rel
  assert p.is_file() and not p.is_symlink() and pin(p.read_bytes())==r[kind]
  files[rel]=p
for folder,scope in [('controls','evidence/controls'),('packet','evidence/preparation'),('transports','evidence/provider-transports')]:
 for p in sorted((root/folder).iterdir()):
  if p.is_file():files[scope+'/'+p.name]=p
for p in sorted((root/'cache-recovery001').iterdir()):
 if p.is_file() and p.suffix in ('.json','.log','.lean'):files['evidence/recovery001/'+p.name]=p
for name in ['prepare_exact_parents.py','run_exact_source_recovery.py','encode_recovered_object_once.py','parent-materialization-attempt001.json','static-preparation-audit.json','recovery-encoding-reservation.json','recovery-object-transport-manifest.json','NineZero5.recovery-object.gzip.b64']:
 files['evidence/'+name]=root/name
rows=[]
for name,p in sorted(files.items()):
 b=p.read_bytes();rows.append({'path':name,**pin(b),'local_origin':str(p),'compression_method':'ZIP_STORED'})
assert len([r for r in rows if r['path'].startswith('lib/')])==12
assert len([r for r in rows if r['path'].startswith('sources/')])==12
manifest={'schema':'p196.orbit.ninezero-recovery.raw-library-archive-manifest.v1',
 'purpose':'Lossless raw cache checkpoint for eleven unchanged accepted parents and the identical recovered NineZero5 object.',
 'source':cfg['candidate']['source'],'object':gate['object'],
 'recovery_gate':pin((root/'cache-recovery001/result.json').read_bytes()),
 'complete_physical_index':pin((root/'packet/completion-index.json').read_bytes()),
 'parent_pairs':11,'recovered_target_pairs':1,'new_mathematical_credit':0,
 'archive_entry_compression':'ZIP_STORED','object_encoder_invocations_for_archive':0,
 'entries':rows,'entry_count_excluding_manifest':len(rows),'uncompressed_bytes_excluding_manifest':sum(r['bytes'] for r in rows)}
manifest_bytes=(json.dumps(manifest,indent=2)+'\n').encode()
mp=root/'raw-library-archive-manifest.json';mp.write_bytes(manifest_bytes);mp.chmod(0o444)
def info(name):
 z=zipfile.ZipInfo(name,date_time=(1980,1,1,0,0,0));z.compress_type=zipfile.ZIP_STORED;z.create_system=3;z.external_attr=(stat.S_IFREG|0o444)<<16;return z
with zipfile.ZipFile(dest,'x',compression=zipfile.ZIP_STORED,allowZip64=True) as z:
 for row in rows:z.writestr(info(row['path']),files[row['path']].read_bytes())
 z.writestr(info('ARCHIVE_MANIFEST.json'),manifest_bytes)
dest.chmod(0o444)
with zipfile.ZipFile(dest) as z:
 assert set(z.namelist())=={r['path'] for r in rows}|{'ARCHIVE_MANIFEST.json'}
 for row in rows:
  e=z.getinfo(row['path']);assert e.compress_type==zipfile.ZIP_STORED
  assert pin(z.read(e))=={k:row[k] for k in ('blob','sha256','bytes')}
 assert z.read('ARCHIVE_MANIFEST.json')==manifest_bytes
receipt={'schema':'p196.orbit.ninezero-recovery.raw-library-archive-build.v1',
 'status':'PASS_COMPLETE_STORED_ARCHIVE_WHOLE_ENTRY_COMPARISONS',
 'archive_path':str(dest),'archive_identity':pin(dest.read_bytes()),'manifest':pin(manifest_bytes),
 'entry_count':len(rows)+1,'raw_pairs':12,'accepted_parent_pairs':11,'recovered_target_pairs':1,
 'entry_hash_comparisons':len(rows)+1,'compression_method':'ZIP_STORED','new_object_encoding_invocations':0,
 'new_mathematical_credit':0,'library_save_status':'PENDING_DIRECT_CREATE'}
rp=root/'raw-library-archive-build.json';rp.write_text(json.dumps(receipt,indent=2)+'\n');rp.chmod(0o444)
print(json.dumps(receipt))
