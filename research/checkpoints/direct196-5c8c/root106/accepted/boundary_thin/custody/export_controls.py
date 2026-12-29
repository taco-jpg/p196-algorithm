#!/usr/bin/env python3
"""Pure byte-only export of the frozen thin singleton controls.
Target native evidence and its raw object are published separately by Root.
No accepted provider object is decoded, rebuilt, replayed, or put in this ZIP.
"""
from pathlib import Path,PurePosixPath
import base64,hashlib,json,os,stat,zipfile
BASE=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
W=BASE/'root104-thirteen-nine-eleven-boundary-clock-native-v1'
OUT=Path(__file__).resolve().parent/'thin_controls_export'
EXPECTED_MANIFEST=dict(bytes=242168,sha256='647ea57fb36148b5d6f8d3e7a42d025ebd03c844f13632b9f8b7de8fd1ead02c',git_blob='d678013910d8bd8a7cc916d7f324a95a45585179')
CORE='P196.Direct196Overflow.BSixFourteenFifteenBoundary'
THIN='P196.Direct196Overflow.BThirteenNineElevenBoundary'
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def exact(b,p):assert dig(b)==normal(p),('complete bytes differ',dig(b),normal(p))
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def relpin(p):return dict(relative_path=str(p.relative_to(OUT)),**dig(p.read_bytes()))
def safe(root,rel):
    q=PurePosixPath(rel);assert rel and not q.is_absolute() and '..' not in q.parts and '\\' not in rel
    p=root;assert not p.is_symlink()
    for part in q.parts:p=p/part;assert not p.is_symlink(),str(p)
    return p
def put(p,b):
    assert not p.exists(),str(p);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);assert p.read_bytes()==b
def jb(j):return (json.dumps(j,indent=2,ensure_ascii=False)+'\n').encode()
def write(p,j):put(p,jb(j))
assert set(os.sched_getaffinity(0))=={6},'byte-only export must use CPU6'
assert not OUT.exists(),'never overwrite an earlier export'
manifest_bytes=(W/'controls/manifest.json').read_bytes();exact(manifest_bytes,EXPECTED_MANIFEST)
M=json.loads(manifest_bytes)
assert (M['provider_count'],M['target_count'],M['graph_count'],M['full_theorem_assertions'],M['definition_signatures'],M['axiom_endpoint_count'])==(128,1,129,2,1,3)
assert M['status']=='PREPARED_UNEXECUTED' and M['core_provider_recompiled'] is False and M['core_provider_replayed'] is False
pathmap_bytes=(W/'path_map.json').read_bytes();pathmap=json.loads(pathmap_bytes)
assert normal(pathmap['frozen_manifest'])==EXPECTED_MANIFEST
mf={row['relative_path']:row for row in M['files']}
assert len(mf)==len(M['files']) and not any(n.startswith(('stage/lib/','stage/attempts/')) or n in ('stage/accepted.json','stage/completion.json') for n in mf)
C=json.loads((W/'controls/config.json').read_bytes());P=json.loads((W/'input/providers.json').read_bytes())
assert len(P['providers'])==128 and len(C['targets'])==1 and C['targets'][0]['module']==THIN and set(C['retained_acceptances'])=={CORE}
assert C['retained_acceptances'][CORE]['completion'] is None and C['retained_acceptances'][CORE]['whole_context_completion'] is False
payloads={};source_paths={}
for rel,row in mf.items():
    p=safe(W,rel);assert p.is_file();b=p.read_bytes();exact(b,row)
    member='context/'+rel;payloads[member]=b
    source_paths[rel]=dict(original_path=str(p),archive_member=member,**dig(b))
for rel,b in [('controls/manifest.json',manifest_bytes),('path_map.json',pathmap_bytes)]:
    assert 'context/'+rel not in payloads;payloads['context/'+rel]=b
    source_paths[rel]=dict(original_path=str(W/rel),archive_member='context/'+rel,**dig(b))
references=[]
for n in P['topological_order']:
    row=P['providers'][n];rel='stage/lib/'+n.replace('.','/')+'.olean';p=safe(W,rel)
    assert p.is_file();exact(p.read_bytes(),row['object'])
    references.append(dict(module=n,relative_path=rel,**normal(row['object']),storage='EXACT_ACCEPTED_PROVIDER_REFERENCE'))
assert len(references)==128 and len({x['module'] for x in references})==128
scope=dict(schema='p196.boundary.thin-clock.control-export-scope.v1',status='EXACT_FROZEN_CONTROL_SNAPSHOT',
 original_root=str(W),frozen_manifest=EXPECTED_MANIFEST,control_map=dig(pathmap_bytes),provider_count=128,target_count=1,graph_count=129,
 full_theorem_assertions=2,definition_signatures=1,definition_body_assertions=1,axiom_endpoint_count=3,
 original_partial_core_publication='2c91a9f7f8acacbebf5a209203eff647b85e472d',
 authored_control_capsule='78b8875b72ac99eab9d49f7b5814f8ba22695edc',
 author_static_review='3792aa41f7033896252fc216db324ea8d72e6762',
 original_pair_control_archive_readback='8aa66a29818daf82a1558f8b5e29fc3ac7a22875',
 target_native_evidence_exported=False,target_native_acceptance_imputed=False,
 original_partial_context_completion_imputed=False,new_native_actions=0,provider_rebuilds=0,provider_replays=0,
 qualification='This is the immutable prepared control snapshot. Its historical PREPARED_UNEXECUTED fields remain literal. Root publishes the later thin singleton native outcome, completion and raw object separately. The accepted core stays qualified by its original partial-context evidence.')
payloads['EXPORT_SCOPE.json']=jb(scope)
payloads['PROVIDER_OBJECT_REFERENCES.json']=jb(references)
payloads['export/export_controls.py']=Path(__file__).read_bytes()
assert all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts for n in payloads)
OUT.mkdir(parents=True)
archive=OUT/'P196_Root104_BoundaryThin_Controls.zip'
with zipfile.ZipFile(archive,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for name,b in sorted(payloads.items()):
        info=zipfile.ZipInfo(name,date_time=(1980,1,1,0,0,0));info.create_system=3
        info.external_attr=(stat.S_IFREG|0o644)<<16;info.compress_type=zipfile.ZIP_DEFLATED
        z.writestr(info,b,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
members=[dict(path=n,**dig(b)) for n,b in sorted(payloads.items())]
with zipfile.ZipFile(archive,'r') as z:
    infos=z.infolist();assert [i.filename for i in infos]==[r['path'] for r in members]
    assert len(infos)==len({i.filename for i in infos})==len(members)
    for info,row in zip(infos,members):
        assert stat.S_ISREG(info.external_attr>>16);b=z.read(info);exact(b,row)
        assert b==payloads[info.filename]
    assert z.testzip() is None
write(OUT/'inventory.json',dict(schema='p196.boundary.archive-inventory.v1',status=scope['status'],member_count=len(members),members=members))
write(OUT/'source_paths.json',source_paths)
report=dict(schema='p196.boundary.thin-clock.controls-export.v1',status=scope['status'],original_root=str(W),
 frozen_manifest=EXPECTED_MANIFEST,control_map=dig(pathmap_bytes),frozen_members=len(M['files']),exported_context_members=len(source_paths),
 provider_references=references,provider_count=128,graph_count=129,target_count=1,full_theorem_assertions=2,definition_signatures=1,axiom_endpoint_count=3,
 whole_archive_member_readback=True,member_readbacks=len(members),zip_crc_test_passed=True,
 new_native_actions=0,target_native_evidence_exported=False,target_native_acceptance_imputed=False,
 source_context_modified=False,source_audits_modified=False,provider_rebuilds=0,provider_replays=0,
 original_partial_context_completion_imputed=False,
 qualification=scope['qualification'])
write(OUT/'report.json',report)
archive_bytes=archive.read_bytes();encoded=base64.b64encode(archive_bytes);parts=[]
for index,start in enumerate(range(0,len(encoded),240000)):
    p=OUT/'parts'/('%04d.b64'%index);put(p,encoded[start:start+240000]+b'\n');parts.append(relpin(p))
reconstructed=base64.b64decode(b''.join((OUT/x['relative_path']).read_bytes()[:-1] for x in parts),validate=True)
assert reconstructed==archive_bytes
descriptor=dict(schema='p196.boundary.archive-transport.v1',status=scope['status'],
 archive=dict(filename=archive.name,**dig(archive_bytes)),archive_git_is_logical_binary_identity=True,
 inventory=relpin(OUT/'inventory.json'),report=relpin(OUT/'report.json'),source_paths=relpin(OUT/'source_paths.json'),
 codec='CONCATENATE_PARTS_REMOVING_ONE_FINAL_LF_PER_PART_THEN_BASE64_DECODE_TO_ZIP',
 parts=parts,part_count=len(parts),whole_archive_member_readback=True,
 publication_status='LOCAL_EXPORT_ONLY_GIT_AND_LIBRARY_PENDING',native_actions=0)
write(OUT/'descriptor.json',descriptor)
for rel,row in mf.items():exact(safe(W,rel).read_bytes(),row)
assert (W/'controls/manifest.json').read_bytes()==manifest_bytes and (W/'path_map.json').read_bytes()==pathmap_bytes
publication=[dict(path=str(p),**relpin(p)) for p in [OUT/'descriptor.json',OUT/'inventory.json',OUT/'report.json',OUT/'source_paths.json']+[OUT/x['relative_path'] for x in parts]]
write(OUT/'publication_rows.json',publication)
result=dict(schema='p196.boundary.thin-clock.control-export-result.v1',status='LOCAL_EXACT_EXPORT_READY_FOR_PUBLICATION',
 archive=pin(archive),descriptor=pin(OUT/'descriptor.json'),inventory=pin(OUT/'inventory.json'),report=pin(OUT/'report.json'),
 source_paths=pin(OUT/'source_paths.json'),publication_rows=pin(OUT/'publication_rows.json'),
 parts=len(parts),members=len(members),publication_text_bodies=len(publication),provider_object_references=128,
 target_native_evidence_exported=False,new_native_actions=0,source_context_modified=False)
write(OUT/'export_result.json',result)
print(json.dumps(result,indent=2))
