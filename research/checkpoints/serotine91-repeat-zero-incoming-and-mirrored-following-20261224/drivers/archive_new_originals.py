from pathlib import Path
import json,hashlib,zipfile
R=Path('/workspace/scratch/ab208c869d0b');D=R/'recovery/new_original_archive';D.mkdir(exist_ok=True)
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
for i in range(5,12):run(f'actual_remaining_{i:02d}_attempt1',f'research_cache/actual_remaining_native/{i:02d}/attempt1')
run('seven_advance_attempt2','research_cache/seven_advance_native/attempt2')
run('seven_four_return_attempt1','research_cache/seven_four_return_native/attempt1')
run('seven_nine_ten_return_attempt1','research_cache/seven_nine_ten_return_native/attempt1')
for n in ['RESTORATION.json','ORIGINAL_DEPENDENCY_REUSE.json']:add('p13_original_restoration/'+n,R/'research_cache/p13_restored_original'/n)
for n in ['run_bound_local_original.py','prepare_leaf_original.py','prepare_actual_remaining_target.py','archive_new_originals.py','ROOT_REPLAY_SEVEN_AND_REMAINING_01_05.json']:add('recovery/'+n,R/'recovery'/n)
for n in ['new_successor_sources','seven_r1_source']:add('publication/'+n+'/PUBLISHED.json',R/'recovery'/n/'PUBLISHED.json')
manifest=dict(schema='p196-seven-and-paired-original-archive-v1',status='EXACT_ORIGINALS_MIXED_PASS_AND_FAILURE',p196_status='UNDECIDED',records=records,files={n:P(b) for n,b in sorted(entries.items())},excluded='Old dependency bodies remain in earlier exact original custody. Full copy/reuse receipts and original activation pin every provider. No failed object is invented; failure source and all raw records are included.')
mb=(json.dumps(manifest,indent=2)+'\n').encode();entries['MANIFEST.json']=mb
name='P196_Seven_and_Paired_Continuation_Originals_2026-12-24.zip';p=D/name
assert not p.exists()
with zipfile.ZipFile(p,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for n,b in sorted(entries.items()):
        zi=zipfile.ZipInfo(n,(2026,12,24,0,0,0));zi.compress_type=zipfile.ZIP_DEFLATED;zi.external_attr=0o100644<<16;z.writestr(zi,b)
with zipfile.ZipFile(p) as z:
    assert z.testzip() is None and set(z.namelist())==set(entries)
    for n,b in entries.items():assert z.read(n)==b,n
receipt=dict(filename=name,local_path=str(p),**P(p.read_bytes()),entries=len(entries),manifest=P(mb),original_runs=[dict(label=x['label'],module=x['result']['module'],status=x['result']['status'],native_processes=x['result']['native_processes']) for x in records],validation='All members CRC and exact full-byte readback passed.')
(D/'ARCHIVE_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
