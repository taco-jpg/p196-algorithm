#!/usr/bin/env python3
"""Preserve selected exact A6 byte bodies; no Lean or checker invocation."""
from pathlib import Path
import gzip,hashlib,io,json,tarfile,zipfile
root=Path('/workspace/scratch/431c7bc01f16/f5_cache_export607/recovery03')
dest=root/'common-custody'
result=json.loads((root/'artifact/f5-accepted-export/RESULT.json').read_text())
rows=[r for r in result['module_records'] if not r['exported']]
assert len(rows)==13
def sha(b): return hashlib.sha256(b).hexdigest()
def git(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
a6=root/'original-A6-artifact.zip'
assert sha(a6.read_bytes())=='a7431d38d9f5f0aebbcb41a44ada8553a16804954890d4e4ab02ab96664376a1'
members=[]
def add(tf,name,data,origin=None):
    info=tarfile.TarInfo(name);info.size=len(data);info.mtime=0;info.mode=0o644;info.uid=0;info.gid=0;info.uname='';info.gname=''
    tf.addfile(info,io.BytesIO(data))
    members.append({'path':name,'bytes':len(data),'sha256':sha(data),'git_blob':git(data),'original_archive_member':origin})
archive=dest/'selected-common-providers.tar.gz'
with archive.open('wb') as raw, gzip.GzipFile(filename='',mode='wb',fileobj=raw,compresslevel=6,mtime=0) as gz, tarfile.open(fileobj=gz,mode='w|',format=tarfile.USTAR_FORMAT) as tf, zipfile.ZipFile(a6) as z:
    for r in sorted(rows,key=lambda x:x['module']):
        base=r['module'].replace('.','/')
        for ext,kind in [('lean','source'),('olean','object'),('trace','trace')]:
            origin='lean/'+base+'.'+ext;data=z.read(origin)
            assert sha(data)==r[kind+'_sha256']
            assert git(data)==r[kind+'_git_blob']
            add(tf,'modules/'+base+'.'+ext,data,origin)
    for name in ['manifest.json','native_replay_ledger_binding.json','verification.json','kernel-replay-ok.json']:
        add(tf,'original-a6/'+name,z.read(name),name)
    add(tf,'F5_EXPORT_RESULT.json',(root/'artifact/f5-accepted-export/RESULT.json').read_bytes())
    add(tf,'ORIGINAL_BYTE_CHECK.json',(dest/'ORIGINAL_BYTE_CHECK.json').read_bytes())
    add(tf,'COMMON_PROVIDER_RESTORATION.json',(root/'COMMON_PROVIDER_RESTORATION.json').read_bytes())
data=archive.read_bytes()
manifest={'schema':'P196SelectedAcceptedCommonProviderCustody/v1','status':'EXACT_ORIGINAL_BYTES_REPACKAGED_TRANSPORT_ONLY','repository':'taco-jpg/p196-algorithm','owner':'607','original_A6_artifact_id':17788453198,'original_A6_zip_sha256':sha(a6.read_bytes()),'accepted_F5_custody_commit':'86d7f0cb7253e3645e00c862ccf9bcb517030041','accepted_F5_module_records':rows,'module_count':13,'source_object_trace_files':39,'native_calls':0,'source_or_object_changes':0,'packaging_note':'A new deterministic transport archive containing selected unchanged original byte bodies. This is not the original full A6 ZIP, a proof rebuild, or new mathematical acceptance.','archive':{'file':archive.name,'bytes':len(data),'sha256':sha(data),'git_blob':git(data)},'members':members}
(dest/'CONTENTS.json').write_text(json.dumps(manifest,indent=2)+'\n')
with tarfile.open(archive,'r:gz') as tf:
    assert len(tf.getmembers())==len(members)
    for item in members:
        b=tf.extractfile(item['path']).read()
        assert len(b)==item['bytes'] and sha(b)==item['sha256'] and git(b)==item['git_blob']
print(json.dumps({'status':'PASS','module_count':13,'files':39,'archive':manifest['archive'],'members':len(members),'native_calls':0}))
