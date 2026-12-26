from pathlib import Path
import json,hashlib,zipfile
R=Path('/workspace/scratch/ab208c869d0b');D=R/'recovery/third_original_archive';D.mkdir(exist_ok=True)
def P(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
entries={};records=[]
def add(name,path):
    b=path.read_bytes();assert name not in entries;entries[name]=b
def run(label,relative):
    d=R/relative;r=json.loads((d/'RESULT.json').read_text());records.append(dict(label=label,result=r))
    for p in sorted(d.rglob('*')):
        if p.is_file() and 'work' not in p.relative_to(d).parts:add(label+'/'+p.relative_to(d).as_posix(),p)
    target=d/'work'/r['module'].replace('.','/')
    for ext in ['.lean','.olean','.ilean','.trace']:
        p=target.with_suffix(ext)
        if p.exists():add(label+'/work/'+p.relative_to(d/'work').as_posix(),p)
for label,relative in [('odd7_corridor_attempt1','odd_seven_corridor_native/attempt1'),('nine_endpoint_corridor_attempt1','nine_endpoint_corridor_native/attempt1'),('seven_fifteen_attempt1','seven_fifteen_following_native/attempt1'),('seven_eleven_attempt1_failure','seven_eleven_return_native/attempt1')]:run(label,'research_cache/'+relative)
p=R/'research_cache/actual_remaining_native/12/attempt2'
if (p/'RESULT.json').exists():run('remaining12_attempt2','research_cache/actual_remaining_native/12/attempt2')
else:
    label='remaining12_attempt2_partial';a=json.loads((p/'ACTIVATION.json').read_text());observed=[]
    for phase in ['compile','replay']:
        observed.append(json.loads((p/'evidence'/f'{phase}.json').read_text()));assert observed[-1]['exit_code']==0
    assert len({x['object_sha256'] for x in observed})==1
    records.append(dict(label=label,result=dict(module=a['module'],status='COMPILE_REPLAY_PASS_FULL_AUDIT_PENDING',native_processes=2,qualification='Two completed native receipts only; the active full audit is deliberately not represented as a completed receipt.',stages=observed)))
    for n in ['ACTIVATION.json','ENDPOINTS.json','ImportedAudit.lean','evidence/compile.json','evidence/compile.log','evidence/replay.json','evidence/replay.log','evidence/dependency-reuse.json']:add(label+'/'+n,p/n)
    for ext in ['.lean','.olean']:
        f=(p/'work'/a['module'].replace('.','/')).with_suffix(ext);add(label+'/work/'+f.relative_to(p/'work').as_posix(),f)
for n in ['run_bound_local_original.py','prepare_leaf_original.py','prepare_leaf_original_flexible_paths.py','archive_third_originals.py']:add('recovery/'+n,R/'recovery'/n)
add('publication/continuation226/PUBLISHED.json',R/'recovery/continuation226/PUBLISHED.json')
manifest=dict(schema='p196-finite-corridor-and-paired-inlet-original-archive-v1',status='EXACT_ORIGINALS_MIXED_PASS_AND_FAILURE',p196_status='UNDECIDED',records=records,files={n:P(b) for n,b in sorted(entries.items())},excluded='Old dependency bodies remain in earlier exact original custody. Full copy/reuse receipts and original activation pin every provider. No failed object is invented; failure source and all raw records are included.')
mb=(json.dumps(manifest,indent=2)+'\n').encode();entries['MANIFEST.json']=mb
name='P196_Finite_Corridors_and_Paired_Inlet_Originals_2026-12-24.zip';p=D/name
assert not p.exists()
with zipfile.ZipFile(p,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for n,b in sorted(entries.items()):
        zi=zipfile.ZipInfo(n,(2026,12,24,0,0,0));zi.compress_type=zipfile.ZIP_DEFLATED;zi.external_attr=0o100644<<16;z.writestr(zi,b)
with zipfile.ZipFile(p) as z:
    assert z.testzip() is None and set(z.namelist())==set(entries)
    for n,b in entries.items():assert z.read(n)==b,n
receipt=dict(filename=name,local_path=str(p),**P(p.read_bytes()),entries=len(entries),manifest=P(mb),original_runs=[dict(label=x['label'],module=x['result']['module'],status=x['result']['status'],native_processes=x['result']['native_processes']) for x in records],validation='All members CRC and exact full-byte readback passed.')
(D/'ARCHIVE_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
