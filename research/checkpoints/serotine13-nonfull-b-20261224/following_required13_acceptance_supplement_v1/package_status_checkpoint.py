from pathlib import Path
import base64,datetime,gzip,hashlib,io,json,tarfile
R=Path('/workspace/scratch/4b38b451f007');D=R/'p196_from100_following_source_supplement';O=R/'p196_following13_acceptance_supplement_checkpoint';O.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest();gitsha=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
assert sha((D/'source_supplement.json').read_bytes())=='53484db236ccae18fcfffc69de6626a8be0ec86727c3c0e833cfc5ba51cdff87'
assert sha((R/'p196_fourteenth_filter_inventory_v2/source_dependency_inventory.json').read_bytes())=='88c6c567d1d17269b1791b01a63765ffafb9c74153f78533532639a1f2c11ae9'
files={n:(D/n).read_bytes() for n in ['bind_original_accepted13.py','source_supplement.before_acceptance51687877016.json','source_supplement.json','package_status_checkpoint.py']}
files['README.md']=('''# Additive acceptance binding, preserved historical source supplement

This preserves the requested23:51UTC acceptance update for the seven required thirteen-row modules. Every tuple is bound to the genuine original run51687877016, acceptance240955fc8ea8bfb34f6e5d9c3ed514f440b2516e, original source/object/full audit, 和 three original stage/log records. No native stage was repeated.

The preceding pending-status supplement is retained unchanged. Frozen original21 source inventory88c6c567d1d17269b1791b01a63765ffafb9c74153f78533532639a1f2c11ae9 remains unchanged. This supplement describes its own preparation-time scope, not the live status of any later workflow. Conditional additional From100/Time113/Window sources remain separate pending targets. No current runner/source count/workflow/ref is changed by this checkpoint.

The actual following closure requires both ZeroGapBValue 和 IncomingCarry as ordinary P196 dependencies: no provenance-only exception is permitted for them. The phase evidence keeps seven original phase objects plus a separately validated R70 guard; original resource limits 和 full audit metadata are preserved.

This record contains no pending-module acceptance assumptions. The original source-only mathematical window is checkpoint33bd30ba93e025653b9ec63a0add34004f3c37d7. Subsequent mathematical source packets remain separate.
''').encode()
manifest={'schema':'p196-r13-following-required13-acceptance-supplement-v1','created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'HISTORICAL_ACCEPTANCE_BINDING_ONLY_NO_GATE_MUTATION','original_source_inventory_unchanged':True,'accepted_original_modules':7,'new_native_processes':0,'new_math_queries':0,'refs_changed':0,'files':{n:{'bytes':len(b),'sha256':sha(b)} for n,b in files.items()}}
files['FILE_MANIFEST.json']=(json.dumps(manifest,indent=2)+'\n').encode()
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w',format=tarfile.USTAR_FORMAT) as tf:
 for n,b in sorted(files.items()):
  t=tarfile.TarInfo(n);t.size=len(b);t.mode=0o644;t.mtime=0;t.uid=t.gid=0;t.uname=t.gname='';tf.addfile(t,io.BytesIO(b))
archive=gzip.compress(buf.getvalue(),mtime=0);(O/'packet.tar.gz').write_bytes(archive)
prefix='research/checkpoints/serotine13-nonfull-b-20261224/following_required13_acceptance_supplement_v1'
payload={'repository_full_name':'taco-jpg/p196-algorithm','parent_sha':'194c0bd7fcf01340ad06961542401a9c37618eee','base_tree_sha':'55439fa2f0257ade2ee74c5232b0fed80ed3a5bc','prefix':prefix,'text_files':[{'path':prefix+'/'+n,'content':b.decode(),'bytes':len(b),'sha256':sha(b),'git_blob_sha':gitsha(b)} for n,b in sorted(files.items())],'archive':{'path':prefix+'/packet.tar.gz','bytes':len(archive),'sha256':sha(archive),'git_blob_sha':gitsha(archive),'base64':base64.b64encode(archive).decode()}}
(O/'publication_payload.json').write_text(json.dumps(payload)+'\n');print(json.dumps({'published_files':len(files)+1,'archive_sha256':sha(archive),'archive_bytes':len(archive)},indent=2))
