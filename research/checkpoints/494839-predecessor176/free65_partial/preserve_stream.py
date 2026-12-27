"""Preserve stopped extraction bytes and inspect written records only."""
from pathlib import Path
from collections import Counter
import base64,gzip,hashlib,json
ROOT=Path('/workspace/scratch/494839441414')
OUT=ROOT/'frontier_free65_edge_partial_custody'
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

execution=ROOT/'frontier_free65_edge_execution01';host=ROOT/'frontier_free65_edge_host01'
process=json.loads((host/'PROCESS.json').read_bytes())
assert process['status']=='ORIGINAL_BYTES_RETAINED_NOT_ADOPTED' and process['termination']=='AGGREGATE_OUTPUT_LIMIT' and process['launch_attempts']==1
assert not (execution/'RESULT.json').exists()
originals=[]
for group,folder in [('host',host),('execution',execution)]:
    for path in sorted(folder.iterdir()):
        assert path.is_file() and not path.is_symlink()
        originals.append(preserve(path,group+'/'+path.name))
nodes={};branches={};requested=set();provider_done=set();phases=Counter();labels=Counter();line_reports={}
for state in json.loads((execution/'INITIAL_STOPS.json').read_bytes())['free65_states']:
    requested.add((state['phase'],*state['key']))
for name in ['NODES.jsonl','BRANCHES.jsonl','EXTERNAL_PROVIDERS.jsonl','UNRESOLVED.jsonl']:
    path=execution/name
    if not path.exists():continue
    complete=0;offset=0;last=None;incomplete=[]
    with path.open('rb') as f:
        for raw in f:
            start=offset;offset+=len(raw)
            if not raw.endswith(b'\n'):
                incomplete.append({'start_byte':start,'pin':pin(raw),'reason':'UNTERMINATED_ORIGINAL_LAST_LINE'});continue
            try:value=json.loads(raw)
            except (ValueError,UnicodeDecodeError) as error:
                incomplete.append({'start_byte':start,'pin':pin(raw),'reason':type(error).__name__});continue
            complete+=1;last=value
            if name=='NODES.jsonl':
                s=value['state'];k=(s['phase'],*s['key']);assert k not in nodes
                nodes[k]={'line':complete,'start_byte':start,'end_byte':offset};phases[s['phase']]+=1
            elif name=='BRANCHES.jsonl':
                k=tuple(value['source']);eta=value['equation']['eta'];assert eta in (0,1)
                prior=branches.setdefault(k,{});assert eta not in prior
                prior[eta]={'line':complete,'start_byte':start,'end_byte':offset};labels[value['disposition']]+=1
                if value['disposition']=='EXPAND_EXISTING_COMPLETED_NEGATIVE':
                    s=value['target'];requested.add((s['phase'],*s['key']))
            elif name=='EXTERNAL_PROVIDERS.jsonl' and value['reference_kind']=='requested_state':
                s=value['state'];provider_done.add((s['phase'],*s['key']))
    line_reports[name]={'original':file_pin(path),'complete_json_lines':complete,'last_complete_record':last,'incomplete_lines':incomplete}
complete_nodes={k for k in nodes if set(branches.get(k,{}))=={0,1}}
unfinished=[{'state':list(k),'node_locator':nodes[k],'durably_recorded_eta_values':sorted(branches.get(k,{})),
             'missing_eta_values':[eta for eta in (0,1) if eta not in branches.get(k,{})]} for k in nodes if k not in complete_nodes]
pending=sorted(requested-complete_nodes-provider_done)
summary={'schema':'p196-free65-stopped-extraction-saved-record-inspection-v1','status':'ORIGINAL_PARTIAL_BYTES_RETAINED_NOT_ADOPTED',
         'host_process':file_pin(host/'PROCESS.json'),'host_status':process['status'],'host_termination':process['termination'],
         'original_files':len(originals),'original_bytes':sum(x['pin']['bytes'] for x in originals),
         'complete_node_records':len(nodes),'both_branch_records_retained':len(complete_nodes),'incomplete_source_obligations':unfinished,
         'complete_branch_records':sum(len(v) for v in branches.values()),'node_phase_counts':dict(phases),'branch_dispositions':dict(labels),
         'exact_requested_state_count':len(requested),'completed_requested_provider_states':len(provider_done),'pending_requested_states':len(pending),
         'line_reports':line_reports,'original_extraction_calls':1,'automatic_retries':0,'new_edge_substitutions':0,
         'new_state_classifications':0,'no_original_bytes_modified':True,
         'qualification':'Saved-record inspection only. The interrupted extraction did not finalize a result. Complete original rows and both written branch records may be reused only by a separately reviewed continuation; unrecorded work is not assumed complete.'}
summary_pin=document(OUT/'PARTIAL_INSPECTION.json',summary)
pending_pin=document(OUT/'PENDING_RECORDED_REQUESTS.json',{'schema':'p196-free65-recorded-pending-states-v1','states':[list(k) for k in pending],
    'qualification':'Derived by set subtraction on already written records. No scalar edge, classifier or path search has been called.'})
derived=[]
for name in ['PARTIAL_INSPECTION.json','PENDING_RECORDED_REQUESTS.json']:
    derived.append(preserve(OUT/name,'derived/'+name))
index_pin=document(OUT/'ORIGINAL_INDEX.json',{'schema':'p196-free65-stopped-original-byte-index-v1','status':summary['status'],'files':originals,
    'derived_inspection':derived,'raw_large_objects_separately_materialized':False})
path=OUT/'ORIGINAL_INDEX.json';physical.append({'path':'ORIGINAL_INDEX.json','local_path':str(path),'pin':file_pin(path)})
plan_pin=document(OUT/'UPLOAD_PLAN.json',{'schema':'p196-free65-stopped-custody-upload-plan-v1','physical_files':physical})
print(json.dumps({'original_index':index_pin,'inspection':summary_pin,'upload_plan':plan_pin,
    'original_files':len(originals),'original_bytes':summary['original_bytes'],'physical_files':len(physical),'transport_bytes':sum(x['pin']['bytes'] for x in physical),
    'node_records':len(nodes),'complete_both_branches':len(complete_nodes),'branch_records':summary['complete_branch_records'],
    'node_phase_counts':dict(phases),'incomplete':unfinished,'pending_requests':len(pending)},indent=2))
