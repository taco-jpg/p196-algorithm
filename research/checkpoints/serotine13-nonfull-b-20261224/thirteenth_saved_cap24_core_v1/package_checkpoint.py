from pathlib import Path
import base64,datetime,gzip,hashlib,io,json,tarfile
R=Path('/workspace/scratch/4b38b451f007');D=R/'p196_thirteenth_saved_residue24';O=R/'p196_thirteenth_saved_residue24_checkpoint';O.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest();gitsha=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
assert sha((D/'result/report.json').read_bytes())=='c017e367c297b12881301eb33e1a64da8e8bdd4f87ce2a68c350f75208177027'
assert sha((D/'BThirteenthSavedWidth22Core.lean.txt').read_bytes())=='c69d090b8a039bd860dd03276f9ad5fd992dc3018ec245c1935d6a2958616265'
files={str(p.relative_to(D)):p.read_bytes() for p in sorted(D.rglob('*')) if p.is_file() and '__pycache__' not in p.parts}
manifest={'schema':'p196-r13-saved-cap24-core-checkpoint-v1','created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'SAVED_GRAPH_DATA_RESULT_WITH_PENDING_FINITE_CORE_LEAN_CERTIFICATE','input_checkpoint':'064ce0b3593c70795a014b17b57978b7389e6d17','prior_separate_failed_attempt':'9be11503ce561293ceea7634035ce4d383b867ce','core_nodes':94,'core_edges':116,'max_core_walk_length':16,'query_exit_code':0,'original_physical_graph_open':True,'unexpanded_physical_nodes':52907,'new_physical_transitions':0,'new_inverse_queries':0,'new_numeric_orbit_evaluations':0,'new_native_processes':0,'new_rank_module_endpoints':4,'pending_large_width_spec_endpoints':1,'files':{n:{'bytes':len(b),'sha256':sha(b)} for n,b in sorted(files.items())}}
files['FILE_MANIFEST.json']=(json.dumps(manifest,indent=2)+'\n').encode()
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w',format=tarfile.USTAR_FORMAT) as tf:
 for n,b in sorted(files.items()):
  t=tarfile.TarInfo(n);t.size=len(b);t.mode=0o644;t.mtime=0;t.uid=t.gid=0;t.uname=t.gname='';tf.addfile(t,io.BytesIO(b))
archive=gzip.compress(buf.getvalue(),mtime=0);(O/'packet.tar.gz').write_bytes(archive)
prefix='research/checkpoints/serotine13-nonfull-b-20261224/thirteenth_saved_cap24_core_v1'
payload={'repository_full_name':'taco-jpg/p196-algorithm','parent_sha':'9be11503ce561293ceea7634035ce4d383b867ce','base_tree_sha':'302396d48ca0d3796e543aeedc0077bbb7bd5cef','prefix':prefix,'text_files':[{'path':prefix+'/'+n,'content':b.decode(),'bytes':len(b),'sha256':sha(b),'git_blob_sha':gitsha(b)} for n,b in sorted(files.items()) if not n.endswith('.gz')],'archive':{'path':prefix+'/packet.tar.gz','bytes':len(archive),'sha256':sha(archive),'git_blob_sha':gitsha(archive),'base64':base64.b64encode(archive).decode()}}
(O/'publication_payload.json').write_text(json.dumps(payload)+'\n');print(json.dumps({'archive_members':len(files),'published_files':len(payload['text_files'])+1,'archive_bytes':len(archive),'archive_sha256':sha(archive)},indent=2))
