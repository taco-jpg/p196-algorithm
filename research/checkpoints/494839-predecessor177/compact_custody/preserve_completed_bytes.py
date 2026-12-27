"""Preserve completed compact extraction originals by bounded streaming; no edge evaluation."""
from pathlib import Path
from collections import Counter
import base64,gzip,hashlib,json
ROOT=Path('/workspace/scratch/494839441414')
OUT=ROOT/'frontier_free65_edge_resume_custody'
OUT.mkdir(exist_ok=False)

def pin(raw):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}

def file_pin(path):
    size=path.stat().st_size;g=hashlib.sha1(b'blob '+str(size).encode()+b'\0');h=hashlib.sha256();n=0
    with path.open('rb') as f:
        while b:=f.read(1048576):g.update(b);h.update(b);n+=len(b)
    assert n==size
    return {'git_blob':g.hexdigest(),'bytes':n,'sha256':h.hexdigest()}

def document(path,value):
    raw=(json.dumps(value,indent=2)+'\n').encode();path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as f:assert f.write(raw)==len(raw)
    return pin(raw)

physical=[]
def preserve(path,relative):
    identity=file_pin(path);row={'path':relative,'original_local_path':str(path),'pin':identity}
    if identity['bytes']<=200000:
        target=OUT/'direct'/relative;target.parent.mkdir(parents=True,exist_ok=True);raw=path.read_bytes()
        with target.open('xb') as f:assert f.write(raw)==len(raw)
        physical.append({'path':'direct/'+relative,'local_path':str(target),'pin':identity})
        row['transport']={'kind':'direct_exact_utf8','path':'direct/'+relative}
        return row
    packed=OUT/'compressed'/(relative.replace('/','_')+'.gz');packed.parent.mkdir(exist_ok=True)
    with path.open('rb') as src,packed.open('xb') as dst:
        with gzip.GzipFile(fileobj=dst,mode='wb',filename='',compresslevel=6,mtime=0) as z:
            while block:=src.read(1048576):z.write(block)
    compressed=file_pin(packed)
    with gzip.open(packed,'rb') as z:
        size=identity['bytes'];g=hashlib.sha1(b'blob '+str(size).encode()+b'\0');h=hashlib.sha256();total=0
        while block:=z.read(1048576):g.update(block);h.update(block);total+=len(block);assert total<=size
    assert {'git_blob':g.hexdigest(),'bytes':total,'sha256':h.hexdigest()}==identity
    parts=[];characters=0
    with packed.open('rb') as f:
        ordinal=0
        while block:=f.read(150000):
            raw=base64.b64encode(block);characters+=len(raw)
            name='transport/'+relative+'/part'+str(ordinal).zfill(4)+'.base64.txt';target=OUT/name;target.parent.mkdir(parents=True,exist_ok=True)
            with target.open('xb') as part:assert part.write(raw)==len(raw)
            item={'path':name,'local_path':str(target),'pin':pin(raw)};physical.append(item)
            parts.append({'ordinal':ordinal,'path':name,'pin':item['pin']});ordinal+=1
    row['transport']={'kind':'exact_gzip_base64_parts','compressed':compressed,'base64_characters':characters,'parts':parts,
                      'raw_git_object_materialized':False,'whole_lossless_local_verification':True}
    return row


execution=ROOT/'frontier_free65_edge_resume_execution01';host=ROOT/'frontier_free65_edge_resume_host01'
process=json.loads((host/'PROCESS.json').read_bytes())
result=json.loads((execution/'RESULT.json').read_bytes())
assert process['status']=='EDGE_OBLIGATION_EXTRACTION_COMPLETE' and process['returncode']==0 and process['termination'] is None
assert process['launch_attempts']==1 and process['error'] is None and process['evidence_errors']==[]
assert result['complete'] is True and result['summary']['unresolved_occurrences']==0
assert result['summary']['original_failed_extraction_adopted'] is False
assert file_pin(execution/'RESULT.json')==process['result']
for entry in result['artifacts']:
    assert file_pin(execution/entry['path'])=={k:entry[k] for k in ('git_blob','bytes','sha256')}
assert not (execution/'FAILURE.json').exists() and not (execution/'CANDIDATE_RESULT.json').exists()
originals=[]
for group,folder in [('host',host),('execution',execution)]:
    for path in sorted(folder.iterdir()):
        assert path.is_file() and not path.is_symlink()
        originals.append(preserve(path,group+'/'+path.name))
assert len(originals)==13
levels=[];all_rows=0;old_keys=0;new_keys=0
with (execution/'NEW_LEVELS.jsonl').open('rb') as f:
    for raw in f:
        assert raw.endswith(b'\n')
        row=json.loads(raw)
        assert row['phase']==25+len(levels)
        assert len({tuple(v) for v in row['rows']})==len(row['rows'])
        levels.append({'phase':row['phase'],'depth':row['depth'],'physical_rows':len(row['rows']),
                       'retained_state_keys':len(row['retained_state_locators']),
                       'fresh_state_keys':len(row['new_state_keys'])})
        all_rows+=len(row['rows']);old_keys+=len(row['retained_state_locators']);new_keys+=len(row['new_state_keys'])
assert len(levels)==41 and levels[-1]['phase']==65 and levels[-1]['physical_rows']==0
assert all_rows==246390 and old_keys==141284 and new_keys==105106
summary={'schema':'p196-free65-compact-extraction-original-custody-summary-v1',
         'status':'ORIGINAL_COMPACT_EXTRACTION_COMPLETE_FINITE_PROOF_OBLIGATIONS_REMAIN',
         'original_result':file_pin(execution/'RESULT.json'),'original_host':file_pin(host/'PROCESS.json'),
         'original_files':len(originals),'original_bytes':sum(x['pin']['bytes'] for x in originals),
         'host_status':process['status'],'elapsed_seconds':process['elapsed_seconds'],
         'summary':result['summary'],'counts':result['counts'],'new_branch_dispositions':result['stopping_labels'],
         'per_phase_literal_counts':levels,
         'retained_old_custody':{'handoff':'e8a51ca3fbd973ebb9fc0570f91c6986825a572f',
             'physical_index':'b470d5e37dde5b6f0b3f9d4050f44dcde3594a6b',
             'original_index':'7038c884fd8b1cde7f743163291b3621da7adba6',
             'status':'ORIGINAL_BYTES_RETAINED_NOT_ADOPTED','termination':'AGGREGATE_OUTPUT_LIMIT'},
         'combined_source_keys':246390,'combined_branches':492780,
         'inherited_external_shorter_branch_obligations':8618,
         'combined_saved_absence_obligations':2434+58466,
         'combined_late_forest_branch_references':1372+4115,
         'source_invocations_during_custody':0,'edge_substitutions_during_custody':0,
         'classification_updates':0,'old_record_replay':0,'original_payload_reads':0,
         'qualification':'Streaming byte preservation and saved-level counts only. The original failure stays unadopted. Combined records are finite implication obligations, not Lean proofs; absent edges and shorter providers remain explicit.'}
summary_pin=document(OUT/'SUMMARY.json',summary)
derived=[preserve(OUT/'SUMMARY.json','derived/SUMMARY.json')]
index_pin=document(OUT/'ORIGINAL_INDEX.json',{'schema':'p196-free65-compact-original-byte-index-v1',
    'status':summary['status'],'files':originals,'derived_summary':derived,
    'prior_original_custody':summary['retained_old_custody'],'raw_large_objects_separately_materialized':False})
path=OUT/'ORIGINAL_INDEX.json';physical.append({'path':'ORIGINAL_INDEX.json','local_path':str(path),'pin':file_pin(path)})
plan_pin=document(OUT/'UPLOAD_PLAN.json',{'schema':'p196-free65-compact-custody-upload-plan-v1','physical_files':physical})
print(json.dumps({'original_index':index_pin,'summary':summary_pin,'upload_plan':plan_pin,
    'original_files':len(originals),'original_bytes':summary['original_bytes'],'physical_files':len(physical),
    'transport_bytes':sum(x['pin']['bytes'] for x in physical),'rows':all_rows,'new':new_keys,
    'status':summary['status']},indent=2))
