from pathlib import Path
import base64,datetime,gzip,hashlib,io,json,tarfile
R=Path('/workspace/scratch/4b38b451f007'); I=R/'p196_thirteenth_center_continuation2'; O=R/'p196_thirteenth_center_continuation2_checkpoint';O.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
gitsha=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
assert sha((I/'independent_retained_array_review.json').read_bytes())=='2a1f9e09fbf8f24a1027787e3c70886d77ed3471384b698a4ebbea90ebf35a7c'
assert sha((I/'result/witness.json').read_bytes())=='51580bfe47d2d505e0548c712d2926ac7f2ed808e7a075e8d9524f7dc2c0292e'
assert sha((I/'BThirteenthCenterSearchSpec.lean.txt').read_bytes())=='de53397020c3ceabc6dfa26bcafc410fa8f7f5265943b208514690d7bc49e97c'
readme='''# Thirteenth original-clock continuation: ordinary control, open graph

This snapshot preserves one bounded continuation of the existing clock `0100100011000` product. Its input is immutable `b05cdeee00774966774fa57450614d22b3be3a13` (archive `ae4a5097b8a9ac901245ba2a3edeaa2631362b0c6a49460cbe66da12a3311228`). The input prefix came from `2300415ba9307a0b3807462310b163de1d29cae0`; completed twelve-port suffixes came from `52d1d1fd375e72ed7f83f8e040907f2aa5ea147b`.

The run stopped at an ordinary control with `m=14`, source `150402001000000979491201997979394`, first palindrome index14, all15 rows divisible by11, 和 shifted mod9 matching original196 at offset4. These are recorded numerical checks; the new complete-control Lean wrapper is pending. This source is not asserted to belong to the orbit of196. In particular `m=14` fails the later pending original-orbit requirement `m>=22`.

The snapshot contains169933 physical states,266304 edges,629801 residue/depth states,873686 lifted transitions, all parents/cursors/frontiers, 和 the complete witness. There are52907 queued physical states: the graph is open. No universal exclusion or solution ofP196 follows. The exact saved coaccessible core for this witness has61 states 和 no cycle; this does not rule out cycles outside that saved core.

The independent review compares all retained data prefixes byte-for-byte after decompression, verifies the interrupted35/40-child expansion, ensures no new edge originated from an already completed physical node, 和 binds the original accepted SearchSpec source/object/audit to genuine run51687877016. It did not generate transitions, recompute numerical orbits, or run Lean. The accepted SearchSpec supplies a necessary original-centre qualification theorem; it is not an acceptance of this numerical graph.

`SNAPSHOT_MANIFEST.json` binds every archive member, the concatenated archive, 和 its ordered parts. Concatenate `snapshot.part*` in name order to recover `snapshot.tar.gz`, verify itsSHA256, then extract. The archive retains original raw bytes. `continue_thirteenth.py` describes the completed run; its one-shot guard prohibits automatic rerun. Future continuation must use this exact saved frontier 和 an explicitly authorized predicate/cap. The original physical dependencies remain pinned in the script 和 linked immutable input checkpoints.

Native proof processes for this continuation/review:0. Ref/workflow changes by this publication:0.
'''
(I/'README.md').write_text(readme)
files={str(p.relative_to(I)):p.read_bytes() for p in sorted(I.rglob('*')) if p.is_file() and '__pycache__' not in p.parts}
files['previous_snapshot/SNAPSHOT_MANIFEST.json']=(R/'p196_thirteenth_center_continuation/SNAPSHOT_MANIFEST.json').read_bytes()
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w',format=tarfile.USTAR_FORMAT) as tf:
 for n,b in sorted(files.items()):
  t=tarfile.TarInfo(n);t.size=len(b);t.mode=0o644;t.mtime=0;t.uid=t.gid=0;t.uname=t.gname='';tf.addfile(t,io.BytesIO(b))
archive=gzip.compress(buf.getvalue(),compresslevel=9,mtime=0);(O/'snapshot.tar.gz').write_bytes(archive)
parts=[]
for i,start in enumerate(range(0,len(archive),500000)):
 b=archive[start:start+500000];n=f'snapshot.part{i:03d}';(O/n).write_bytes(b)
 parts.append({'name':n,'bytes':len(b),'sha256':sha(b),'git_blob_sha':gitsha(b)})
report=json.loads(files['result/report.json'])
manifest={'schema':'p196-r13-thirteenth-centre-continuation2-snapshot-v1','created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'status':'ORDINARY_M14_CONTROL_NUMERICAL_ONLY_OPEN_GRAPH','input_checkpoint':report['input_checkpoint'],'input_archive_sha256':report['input_archive_sha256'],
 'archive_bytes':len(archive),'archive_sha256':sha(archive),'parts':parts,'files':{n:{'bytes':len(b),'sha256':sha(b)} for n,b in sorted(files.items())},
 'physical_states':169933,'physical_edges':266304,'augmented_states':629801,'augmented_transitions':873686,
 'accepted_search_spec_acceptance_commit':'240955fc8ea8bfb34f6e5d9c3ed514f440b2516e','numerical_control_lean_status':'PENDING','actual196_membership_claimed':False,'physical_graph_closed':False,'native_processes':0,'refs_changed':0}
mb=(json.dumps(manifest,indent=2)+'\n').encode();(O/'SNAPSHOT_MANIFEST.json').write_bytes(mb)
prefix='research/checkpoints/serotine13-nonfull-b-20261224/thirteenth_center_continuation2_v1'
small={n:b for n,b in files.items() if not n.endswith('.gz')};small['SNAPSHOT_MANIFEST.json']=mb
payload={'repository_full_name':'taco-jpg/p196-algorithm','parent_sha':'240955fc8ea8bfb34f6e5d9c3ed514f440b2516e','base_tree_sha':'78ce427904c20096014904cb6c2e6ebd3d6df004','prefix':prefix,
 'text_files':[{'path':prefix+'/'+n,'content':b.decode(),'bytes':len(b),'sha256':sha(b),'git_blob_sha':gitsha(b)} for n,b in sorted(small.items())],
 'parts':[{'path':prefix+'/'+x['name'],'local_path':str(O/x['name']),**x} for x in parts],
 'archive':{'bytes':len(archive),'sha256':sha(archive)}}
(O/'publication_payload.json').write_text(json.dumps(payload)+'\n')
print(json.dumps({'archive_bytes':len(archive),'archive_sha256':sha(archive),'parts':len(parts),'text_files':len(small),'archive_members':len(files),'payload':str(O/'publication_payload.json')},indent=2))
