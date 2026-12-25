from pathlib import Path
import base64,datetime,gzip,hashlib,io,json,tarfile
R=Path('/workspace/scratch/4b38b451f007');D=R/'p196_thirteenth_center_control';O=R/'p196_thirteenth_center_control_checkpoint';O.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest();gitsha=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
assert sha((D/'BThirteenthCenterControl.lean.txt').read_bytes())=='b46b6db82b74634e31b53756b15ee72d5085407e8a8102cb26000e94762d1365'
assert sha((D/'BThirteenthCenterControl.ImportedAudit.lean.txt').read_bytes())=='819cfb8df10c6d6c287f2079837c77b7c8e30a8f85aa47cca2101fc3e658cb16'
assert sha((D/'independent_source_review.json').read_bytes())=='f9e048e71cadd935c37b196e0b95a278a63f88909ba22f61acf2db922bf724cd'
files={p.name:p.read_bytes() for p in sorted(D.iterdir()) if p.is_file()}
w=R/'p196_thirteenth_center_continuation2/result/witness.json';files['original_saved_witness.json']=w.read_bytes()
manifest={'schema':'p196-r13-thirteenth-center-control-pending-v1','created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'SOURCE_API_FULL_TYPE_REVIEW_PASSED_NATIVE_PENDING','new_modules':1,'public_endpoints':17,'full_type_imported_examples':17,'native_processes':0,'new_mathematical_queries':0,'actual196_membership_claimed':False,'files':{n:{'bytes':len(b),'sha256':sha(b)} for n,b in sorted(files.items())}}
files['FILE_MANIFEST.json']=(json.dumps(manifest,indent=2)+'\n').encode()
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w',format=tarfile.USTAR_FORMAT) as tf:
 for n,b in sorted(files.items()):
  t=tarfile.TarInfo(n);t.size=len(b);t.mode=0o644;t.mtime=0;t.uid=t.gid=0;t.uname=t.gname='';tf.addfile(t,io.BytesIO(b))
archive=gzip.compress(buf.getvalue(),mtime=0);(O/'packet.tar.gz').write_bytes(archive)
prefix='research/checkpoints/serotine13-nonfull-b-20261224/thirteenth_center_control_pending_v1'
payload={'repository_full_name':'taco-jpg/p196-algorithm','parent_sha':'064ce0b3593c70795a014b17b57978b7389e6d17','base_tree_sha':'3593491de3c494eb955b141c8b5f8bf68225b486','prefix':prefix,'text_files':[{'path':prefix+'/'+n,'content':b.decode(),'bytes':len(b),'sha256':sha(b),'git_blob_sha':gitsha(b)} for n,b in sorted(files.items())],'archive':{'path':prefix+'/packet.tar.gz','bytes':len(archive),'sha256':sha(archive),'git_blob_sha':gitsha(archive),'base64':base64.b64encode(archive).decode()}}
(O/'publication_payload.json').write_text(json.dumps(payload)+'\n')
print(json.dumps({'files':len(files)+1,'archive_bytes':len(archive),'archive_sha256':sha(archive),'payload':str(O/'publication_payload.json')},indent=2))
