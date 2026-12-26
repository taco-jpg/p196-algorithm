from pathlib import Path
import json,hashlib,zipfile
R=Path('/workspace/scratch/ab208c869d0b');D=R/'recovery/second_original_archive';D.mkdir(exist_ok=True)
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
for label,relative in [('remaining11_attempt2','actual_remaining_native/11/attempt2'),('remaining12_attempt1_failure','actual_remaining_native/12/attempt1'),('odd78_attempt1','odd_seven_eight_native/attempt1'),('seven_nine_attempt2','seven_nine_ten_return_native/attempt2'),('one_low_terminal14_attempt1','one_low_terminal_rows_native/attempt1'),('nine_endpoint_attempt1','nine_endpoint_native/attempt1'),('fourteen_core23_attempt1','fourteen_physical_core_native/attempt1')]:run(label,'research_cache/'+relative)
for folder in ['mirrored_seventeen_restoration','seventeen_following_restoration','four_small_following_restoration']:
    for n in ['RESTORATION.json','ORIGINAL_DEPENDENCY_REUSE.json']:add('restorations/'+folder+'/'+n,R/'research_cache'/folder/n)
for n in ['run_bound_local_original.py','prepare_leaf_original.py','prepare_actual_final_target.py','prepare_remaining12_delimiter.py','archive_second_originals.py']:add('recovery/'+n,R/'recovery'/n)
for n in ['core_endpoint_sources','continuation224']:add('publication/'+n+'/PUBLISHED.json',R/'recovery'/n/'PUBLISHED.json')
manifest=dict(schema='p196-odd78-core-mirrored-exit-original-archive-v1',status='EXACT_ORIGINALS_MIXED_PASS_AND_FAILURE',p196_status='UNDECIDED',records=records,files={n:P(b) for n,b in sorted(entries.items())},excluded='Old dependency bodies remain in earlier exact original custody. Full copy/reuse receipts and original activation pin every provider. No failed object is invented; failure source and all raw records are included.')
mb=(json.dumps(manifest,indent=2)+'\n').encode();entries['MANIFEST.json']=mb
name='P196_Odd78_Core_and_MirroredExit_Originals_2026-12-24.zip';p=D/name
assert not p.exists()
with zipfile.ZipFile(p,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for n,b in sorted(entries.items()):
        zi=zipfile.ZipInfo(n,(2026,12,24,0,0,0));zi.compress_type=zipfile.ZIP_DEFLATED;zi.external_attr=0o100644<<16;z.writestr(zi,b)
with zipfile.ZipFile(p) as z:
    assert z.testzip() is None and set(z.namelist())==set(entries)
    for n,b in entries.items():assert z.read(n)==b,n
receipt=dict(filename=name,local_path=str(p),**P(p.read_bytes()),entries=len(entries),manifest=P(mb),original_runs=[dict(label=x['label'],module=x['result']['module'],status=x['result']['status'],native_processes=x['result']['native_processes']) for x in records],validation='All members CRC and exact full-byte readback passed.')
(D/'ARCHIVE_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
