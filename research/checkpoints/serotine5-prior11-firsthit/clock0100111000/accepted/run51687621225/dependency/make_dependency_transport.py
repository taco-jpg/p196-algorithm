#!/usr/bin/env python3
"""Copy-only deterministic carrier of the one genuinely accepted Clock object."""
from pathlib import Path
import gzip,hashlib,io,json,tarfile
ROOT=Path(__file__).resolve().parent
BASE=ROOT/'intake'
MODULE='P196.Actual196NongrowthAdjacency.Clock0100111000Control'
receipt=json.loads((BASE/'intake_receipt.json').read_bytes())
assert receipt['native_acceptance'] is True and receipt['status']=='ORIGINAL_CLOCK0100111000_TWO_ENDPOINTS_ACCEPTED'
assert receipt['errors']==[] and receipt['new_targets']==1 and receipt['new_endpoints']==2
assert receipt['original_native_stages']==3 and receipt['old_dependency_builds']==receipt['old_dependency_replays']==0
assert receipt['source_commit']=='ca25a674b6f053c892d6c1a11317586d4a981bdf'
assert receipt['workflow_run']==51687621225 and receipt['workflow_job']==159777948626
assert receipt['workflow_attempt']==1 and receipt['artifact_id']==17809692609
assert receipt['archive_sha256']=='1443d51e3f05b5361473d3e52a05d597fb0651258dfc7a3585a62e3de1bf2250'
assert set(receipt['accepted_targets'])=={MODULE}
accepted=receipt['accepted_targets'][MODULE]
assert accepted['source_sha256']=='7bab7f1ffb52281c693267d21ab3cd60f671c8361846209b240f3a7481fadeda'
assert accepted['audit_source_sha256']=='0d269683bddda9dc740fc6ba5c69994c0b7930bea479a95a804b5018ede65ae4'
binding=json.loads((BASE/'binding.original.json').read_bytes())
candidate,=binding['candidates']
endpoints=candidate['endpoints']
assert candidate['module']==MODULE and endpoints==[MODULE+'.ordinary_control',MODULE+'.row_one_third_coefficient_eq_fourteen']
assert set(accepted['axioms'])==set(endpoints)
observed=json.loads((BASE/'observed_members.json').read_bytes())
stem=MODULE.replace('.','/')
mapping={stem+'.lean':accepted['source_member'],stem+'.olean':accepted['object_member'],
    'audits/Clock0100111000Control.lean':accepted['audit_member'],
    'proof/result.json':'proof/result.json','runtime/runtime-receipt.json':'runtime/runtime-receipt.json',
    'runtime/toolchain-download.json':'runtime/toolchain-download.json',
    'runtime/compiler-pin.json':'runtime/compiler-pin.json',
    'runtime/checker-provenance.json':'runtime/checker-provenance.json',
    'runtime/checker-build.log':'runtime/checker-build.log',
    'runtime/setup.log':'runtime/setup.log','artifact_provenance.json':'artifact_provenance.json'}
for stage in ['compile','replay','audit']:
    name='Clock0100111000Control-'+stage+'.log';mapping['proof/'+name]='proof/'+name
payload={};files={}
for name,original in mapping.items():
    raw=(BASE/'original'/original).read_bytes()
    identity={'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
    assert identity==observed[original]
    payload[name]=raw
    files[name]={**identity,'original_member':original,
        'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
for name,local in [('intake/intake_receipt.json',BASE/'intake_receipt.json'),('metadata/binding.original.json',BASE/'binding.original.json')]:
    raw=local.read_bytes();payload[name]=raw
    files[name]={'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
        'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
        'origin':'Actual reviewed data-only intake; not an original artifact member.'}
assert files[stem+'.olean']['sha256']==accepted['object_sha256']
manifest={'schema':'p196-copy-only-accepted-dependency-v1',
    'status':'COPY_ONLY_TRANSPORT_OF_ORIGINAL_ACCEPTED_OBJECT','module':MODULE,
    'source_commit':receipt['source_commit'],'workflow_run':receipt['workflow_run'],
    'workflow_job':receipt['workflow_job'],'workflow_attempt':receipt['workflow_attempt'],
    'artifact_id':receipt['artifact_id'],'original_archive_sha256':receipt['archive_sha256'],
    'original_archive_bytes':receipt['archive_bytes'],'original_primary_result':files['proof/result.json'],
    'source_sha256':accepted['source_sha256'],'object_sha256':accepted['object_sha256'],
    'object_bytes':accepted['object_bytes'],'audit_source_sha256':accepted['audit_source_sha256'],
    'axioms':accepted['axioms'],'literal_type_check_endpoints':endpoints,
    'passive_imports':receipt['passive_imports'],'trace':None,'lake_accepted_key':None,
    'synthetic_trace_or_key_created':False,'compiler_invocations':0,'checker_invocations':0,
    'proof_replays':0,'files':files}
manifest_bytes=(json.dumps(manifest,indent=2,sort_keys=True)+'\n').encode();payload['manifest.json']=manifest_bytes
tarbytes=io.BytesIO()
with tarfile.open(fileobj=tarbytes,mode='w',format=tarfile.PAX_FORMAT) as archive:
    for name,raw in sorted(payload.items()):
        info=tarfile.TarInfo(name);info.size=len(raw);info.mtime=0
        info.uid=info.gid=0;info.uname=info.gname='';info.mode=0o444
        archive.addfile(info,io.BytesIO(raw))
destination=ROOT/'clock0100111000-accepted-dependency.tar.gz'
with destination.open('xb') as stream:
    with gzip.GzipFile(filename='',fileobj=stream,mode='wb',mtime=0,compresslevel=9) as compressor:
        compressor.write(tarbytes.getvalue())
raw=destination.read_bytes()
identity={'path':str(destination),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
    'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
    'manifest_sha256':hashlib.sha256(manifest_bytes).hexdigest(),'members':files,
    'proof_actions':0,'source_commit':receipt['source_commit'],'workflow_run':receipt['workflow_run']}
with (ROOT/'clock_dependency_transport_manifest.json').open('xb') as stream:stream.write(manifest_bytes)
with (ROOT/'clock_dependency_transport_receipt.json').open('x') as stream:stream.write(json.dumps(identity,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in identity.items() if k!='members'}))
