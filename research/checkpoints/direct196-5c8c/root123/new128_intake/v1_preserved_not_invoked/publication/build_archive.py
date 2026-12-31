#!/usr/bin/env python3
from pathlib import Path
import base64,hashlib,json,zipfile
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root121-independent-three-native-v1')
D=Path('/workspace/library-files/p196-root120-runtime-provider-recovery-5c8c105226cc')
X=Path('/workspace/library-files/p196-root121-independent-three-controls-export-5c8c105226cc')
def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def exact(b,p):
 assert pin(b)=={k:p[k] for k in ('bytes','sha256','git_blob')}
def dump(p,d):
 p.write_text(json.dumps(d,indent=2)+'\n')
manifest=json.loads((W/'controls/manifest.json').read_bytes())
items=[]
def add(path,logical,p=None):
 b=path.read_bytes()
 if p is not None:exact(b,p)
 assert path.is_file() and not path.is_symlink()
 name=logical+'.txt' if logical.endswith('.lean') else logical
 assert not name.startswith('/') and '..' not in Path(name).parts
 assert not logical.endswith(('.olean','.so','.tar.gz','.zip'))
 items.append(dict(archive_path=name,materialization_path=str(path),**pin(b)))
for row in manifest['files']:add(W/row['relative_path'],'context/'+row['relative_path'],row)
for name in ['controls/manifest.json','path_map.json']:add(W/name,'context/'+name)
old=json.loads((D/'reference/metadata_inventory').read_bytes())
for i,root in enumerate(old['roots']):
 for row in root['files']:add(Path(root['root'])/row['relative_path'],f'external_metadata/root{i}/'+row['relative_path'],row)
add(D/'current_cache_publication.json','recovery/current_cache_publication.json')
for name in ['runtime_restoration_result.json','runtime_path_binding.json','union128_restoration.json','restore_exact_runtime.py','restore_archived_metadata.py','archived_metadata_restoration.json','restore_providers.local.v2.py','local_io.py','build_new128_context.py']:
 p=D/name
 if p.exists():add(p,'recovery/'+name)
assert len({r['archive_path'] for r in items})==len(items)
members=dict(schema='p196.root121.recoverable-control-members.v1',workspace=str(W),files=items,raw_provider_objects_included=False,runtime_binaries_included=False,new_native_actions=0,qualification='All selected controls and exact external metadata are archived. Existing raw supplier objects and runtime remain recoverable from their separately bound original carriers; no accepted proof replay.')
dump(X/'member_manifest.json',members)
archive=X/'root121_independent_three_controls.zip'
with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for row in items:
  b=Path(row['materialization_path']).read_bytes();exact(b,row)
  info=zipfile.ZipInfo(row['archive_path'],(1980,1,1,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16;z.writestr(info,b)
 z.writestr('member_manifest.json',(X/'member_manifest.json').read_bytes())
with zipfile.ZipFile(archive) as z:
 assert z.testzip() is None
 assert set(z.namelist())=={r['archive_path'] for r in items}|{'member_manifest.json'}
 for row in items:exact(z.read(row['archive_path']),row)
 assert z.read('member_manifest.json')==(X/'member_manifest.json').read_bytes()
b=archive.read_bytes();chunks=[];(X/'parts').mkdir(exist_ok=True)
for i,off in enumerate(range(0,len(b),120000)):
 raw=b[off:off+120000];encoded=base64.b64encode(raw)+b'\n';name=f'parts/{i:03d}.b64.txt';(X/name).write_bytes(encoded)
 assert base64.b64decode(encoded)==raw
 chunks.append(dict(relative_path=name,raw_chunk=pin(raw),**pin(encoded)))
assert b''.join(base64.b64decode((X/x['relative_path']).read_bytes()) for x in chunks)==b
descriptor=dict(schema='p196.root121.control-archive.v1',archive=pin(b),archive_filename=archive.name,codec='base64-each-raw-zip-chunk-then-concatenate-decoded-chunks',parts=chunks,member_manifest=pin((X/'member_manifest.json').read_bytes()),members=len(items)+1,whole_member_readback_verified=True,all_crc_verified=True,native_actions=0,existing_provider_objects_included=False,runtime_binaries_included=False)
dump(X/'archive_descriptor.json',descriptor)
print(json.dumps({'archive':descriptor['archive'],'members':descriptor['members'],'parts':len(chunks),'member_manifest':descriptor['member_manifest'],'descriptor':pin((X/'archive_descriptor.json').read_bytes())}))
