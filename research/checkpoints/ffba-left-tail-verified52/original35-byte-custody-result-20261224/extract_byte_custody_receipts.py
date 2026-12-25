from pathlib import Path
import hashlib,json,re

R=Path(__file__).resolve().parent
for name in ['byte_custody_job160180906124.log','byte_custody_terminal_raw_metadata.json']:
    old=R.parents[1]/'root35'/name
    dest=R/name
    assert old.is_file() and not dest.exists()
    old.rename(dest)
O=R/'byte_custody_receipts'
O.mkdir(exist_ok=False)
raw=(R/'byte_custody_job160180906124.log').read_bytes()
assert len(raw)==33659
assert hashlib.sha256(raw).hexdigest()=='3b1f8d9b5c11f8a85b71c399ca349dee84acb26cf88349873474e26883798bd3'
assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='60d1b70e82464ecd458cbf66f8cdd3aa8733a0f0'
lines=[re.sub(r'^\d{4}-\d\d-\d\dT[^ ]+ ','',s) for s in raw.decode().splitlines()]
pins={};sizes={};frames=[];active=None;buffer=[]
expected={
 'checkout.json':('464691d0af629e2bb33aeaf6c1e3bb7b8c00e0735f31ff7a430e9380e0b80d89',731),
 'report.json':('6d85ebde54317eb6a41d8712cc0e20a2faf74eca4759e54e3acb551002dcbf04',2314),
 'observed_steps.json':('a0e07dfd8a9785f0bf51b8630dded57eabfd90be6bd0aff00d759c1c0e825ada',324)}
for line in lines:
    m=re.fullmatch(r'RECEIPT_SHA256 ([0-9a-f]{64}) (.+)',line)
    if m:
        assert m[2] not in pins
        pins[m[2]]=m[1]
    m=re.fullmatch(r'RECEIPT_UTF8_BYTES (\d+) (.+)',line)
    if m:
        assert m[2] not in sizes
        sizes[m[2]]=int(m[1])
    if line.startswith('BEGIN_FULL_RECEIPT '):
        assert active is None
        active=line.removeprefix('BEGIN_FULL_RECEIPT ')
        assert active in expected
        buffer=[]
        continue
    if line.startswith('END_FULL_RECEIPT '):
        assert active==line.removeprefix('END_FULL_RECEIPT ')
        b=('\n'.join(buffer)+'\n').encode()
        assert (hashlib.sha256(b).hexdigest(),len(b))==expected[active]==(pins[active],sizes[active])
        json.loads(b)
        (O/active).write_bytes(b)
        frames.append({'path':active,'sha256':pins[active],'bytes':len(b)})
        active=None;buffer=[]
        continue
    if active is not None: buffer.append(line)
assert active is None and len(frames)==len(pins)==len(sizes)==3
C=json.loads((O/'checkout.json').read_bytes())
P=json.loads((O/'report.json').read_bytes())
S=json.loads((O/'observed_steps.json').read_bytes())
meta=json.loads((R/'byte_custody_terminal_raw_metadata.json').read_bytes())
def unwrap(v):
    while isinstance(v,dict) and 'structuredContent' in v: v=v['structuredContent']
    return v
jobs=unwrap(meta['job'])['jobs'];artifacts=unwrap(meta['artifacts'])['artifacts']
assert len(jobs)==1 and len(artifacts)==1
job=jobs[0];artifact=artifacts[0]
run=51812614975;head='85ba728394fadcb984a6c5d87d63f1411acb7111'
branch='research/ffba-original35-byte-custody-20261224'
assert job['id']==160180906124 and job['run_id']==run
assert job['status']=='completed' and job['conclusion']=='success'
assert all(x['status']=='completed' and x['conclusion']=='success' for x in job['steps'])
assert P['status']=='PASS_EXACT_ORIGINAL_ZIP_IN_LOSSLESS_GZIP_ENVELOPE' and P['phase']=='complete'
assert P['custody_run']=={'attempt':'1','event':'push','head':head,'id':str(run),'ref':'refs/heads/'+branch,'repository':'taco-jpg/p196-algorithm'}
assert S['attempt']=='1' and S['run']==str(run) and S['head']==head
assert S['checkout_outcome']==S['custody_outcome']=='success' and S['report_present'] is True
assert C['head']==head and C['run']==str(run) and C['status']=='PASS_EXACT_BYTE_CUSTODY_SOURCE'
assert C['files']=={
 'byte_custody.py':['a09487df245fdce5c026b2c562046c59e6012d80e328e18f6113bfbd6f77107a',7804],
 'inputs.json':['68889f5ab52cb8fb2226a49323362e3333fc03857b73434b58570acd2fc3fd8d',1354],
 'pinned_downloader.py':['904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb',19237],
 'restore_original.py':['e5c9042e45e12cd51075d7a9ea09c558dbfc6a39dbab0a9901e48c494e139ed4',2532]}
assert P['download_calls']==P['artifact_metadata_requests']==1
assert P['download_status']=='DOWNLOADED_EXACT_ZIP'
for k in ['checker_calls','intake_calls','lean_calls','metadata_reader_calls','proof_replays','original_zip_member_reads','unzip_calls']:
    assert P[k]==0
for k in ['accepted_count_changed','original_payload_modified','original_proof_run_reexecuted','original_zip_structure_opened']:
    assert P[k] is False
original={'bytes':541178142,'sha256':'ea9295528ce3d92458a297970f12b2c38cf4d89a51083725ea66362c3deacc6a'}
assert P['original_download_verified']==original
assert P['roundtrip']=={**original,'gzip_crc_checked':True}
assert P['original']['artifact']=={**original,'id':17855232578,'name':'p196-exact488-completion35-51802970569-1'}
assert P['original']['run_id']==51802970569 and P['original']['job_id']==160150227511
assert P['original']['head']=='b46b5169afd98dd2065fe1145de7f95cf5155805' and P['original']['attempt']==1
assert P['envelope']=={'bytes':131226892,'compression_level':9,'filename':'P196_Completion35_Original_51802970569.zip.gz','format':'gzip','mtime':0,'sha256':'13f48b32503689f3cca0eda52cff5bf9d1a92f9b24a9fdfea8c0717f0043d2ef'}
assert artifact['id']==17859330970 and artifact['name']=='p196-original35-byte-custody-51812614975-1'
assert artifact['size_in_bytes']==131546690 and artifact['expired'] is False
assert artifact['digest']=='sha256:a148a7b8b0c2d6a5e14254bd4bcacab14d87d0e65b6527ebc14ebe0fc90bbcaa'
assert artifact['workflow_run']['id']==run and artifact['workflow_run']['head_sha']==head and artifact['workflow_run']['head_branch']==branch
assert any('SHA256 digest of uploaded artifact zip is '+artifact['digest'].removeprefix('sha256:') in x for x in lines)
assert any('Final size is 131546690 bytes. Artifact ID is 17859330970' in x for x in lines)
report={
 'schema':'p196-original35-byte-custody-terminal-adoption/v1',
 'status':'PASS_EXACT_ORIGINAL_BYTES_CUSTODIED_NATIVE_RESTORATION_PENDING',
 'run':run,'job':160180906124,'attempt':1,'head':head,'branch':branch,
 'log':{'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'git_blob_sha':'60d1b70e82464ecd458cbf66f8cdd3aa8733a0f0','fetch_calls':1},
 'frames':frames,'artifact':artifact,'envelope':P['envelope'],'original':P['original'],
 'source_reviews':{'root':'5de3a7aec51ac0f5a18786089f5af3c4f7a86cb785405719bf4bc3af158d1b37','cap':'e463d981fb192d3aa0930614fce8899d4ec43c1acba1ccafccd0bb2df0afc401'},
 'accepted_count':501,'new_proof_acceptance':0,'proof_reexecution':False,
 'authorized_handoff':{'owner':'Environment','envelope_artifact_transfer_calls':1,'native_restore_calls':1,'restored_zip_identity':original,'metadata_reader_authorized':False},
 'p196_decided':False}
(R/'byte_custody_terminal_adoption.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
