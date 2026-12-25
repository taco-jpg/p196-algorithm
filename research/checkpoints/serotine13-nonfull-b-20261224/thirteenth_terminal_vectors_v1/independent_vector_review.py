"""Independent review of saved DAG references and encoded vector files only."""
from pathlib import Path
from collections import Counter,defaultdict
from datetime import datetime,timezone
import ast,gzip,hashlib,json,resource,time
ROOT=Path(__file__).resolve().parent
INPUT=ROOT.parent/'p196_thirteenth_backward_boundary'
OUT=ROOT/'result'
CLOCK=(0,1,0,0,1,0,0,0,1,1,0,0,0)
EXPECTED_SCRIPT='fabc995d8a84cab421d5e14d1ed94dccfa468047455f084e4b7f5ca41e37dcad'
resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
resource.setrlimit(resource.RLIMIT_CPU,(30,30))
started=time.monotonic()
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
assert sha(ROOT/'materialize_terminal_vectors.py')==EXPECTED_SCRIPT
report=load(OUT/'report.json')
assert sha(OUT/'report.json').startswith('4faf19e9')
assert report['script_sha256']==EXPECTED_SCRIPT
assert report['status']=='COMPLETE_DATA_ONLY_TERMINAL_VECTOR_MATERIALIZATION'
module=ast.parse((ROOT/'materialize_terminal_vectors.py').read_text())
imports=[]
for n in ast.walk(module):
 if isinstance(n,ast.Import):imports.extend(a.name for a in n.names)
 elif isinstance(n,ast.ImportFrom):imports.append(n.module)
assert set(imports)<={'pathlib','collections','datetime','gzip','hashlib','json','os','resource','time'}
for name,digest in report['input_sha256'].items():assert sha(INPUT/name)==digest,name
assert load(INPUT/'independent_data_review.json')['status'].startswith('PASS')
entries={}
with (INPUT/'result/original_answers.jsonl').open() as f:
 for line in f:
  row=json.loads(line);assert row['id'] not in entries;entries[row['id']]=row
assert len(entries)==38516

def tail(v):return (tuple(v[0]),v[1])
def encode(p):
 assert len(p)==5
 h,lo,hi,delay,started=p
 assert all(type(v) is int for v in [h,lo,hi,delay])
 assert h in (0,1) and lo in (0,1) and hi in (0,1) and started is True
 assert delay==-1 if h==0 else 0<=delay<=9
 return h+2*lo+4*hi+8+16*(delay+1)
def check_record(record):
 assert len(record)==14 and record[-1]<10
 for j,code in enumerate(record[:-1]):
  h,lo,hi,started,delay=code&1,(code>>1)&1,(code>>2)&1,bool(code&8),(code>>4)-1
  assert h==CLOCK[j] and encode((h,lo,hi,delay,started))==code

views={}
for mode in report['outputs']:
 label=mode['mode'];p=OUT/mode['path_file'];z=OUT/mode['compressed_file']
 assert sha(p)==mode['path_file_sha256'] and sha(z)==mode['compressed_sha256']
 assert z.stat().st_size==mode['compressed_bytes']
 raw=p.read_bytes();assert len(raw)%14==0
 records=[raw[i:i+14] for i in range(0,len(raw),14)]
 for record in records:check_record(record)
 unique=set(records);ordered=sorted(unique);compressed=gzip.decompress(z.read_bytes())
 assert compressed==b''.join(ordered)
 assert hashlib.sha256(compressed).hexdigest()==mode['sorted_vector_sha256']
 assert mode['vector_bytes']==14 and len(records)==mode['list_paths']
 assert len(unique)==mode['distinct_vectors']
 assert {str(k):v for k,v in sorted(Counter(r[-1] for r in records).items())}==mode['path_counts_by_source_digit']
 assert {str(k):v for k,v in sorted(Counter(r[-1] for r in unique).items())}==mode['distinct_vectors_by_source_digit']
 assert sorted({x for r in unique for x in r[:13]})==mode['distinct_port_codes']
 assert [sorted({r[j] for r in unique}) for j in range(13)]==mode['distinct_codes_by_port']
 views[label]={'paths':len(records),'unique':len(unique),'duplicates':len(records)-len(unique),'sha256':sha(p)}
 del raw,records,unique,ordered,compressed
assert set(views)=={'generic','full_word'}
dag=load(INPUT/'result/generic_bounded_terminal.json')
incoming={}
for layer in dag['layers_reverse_order']:
 row=layer['row'];assert row not in incoming
 groups=defaultdict(list)
 for idx,pos in layer['original_edge_refs']:
  entry=entries[idx]
  assert entry['type']==layer['type'] and 0<=pos<len(entry['outputs'])
  assert entry['state'][0]==CLOCK[row]
  groups[tail(entry['outputs'][pos])].append((encode(entry['state']),tail(entry['input'])))
 incoming[row]=groups
assert set(incoming)==set(range(13))
counts=Counter()
# This walks only already saved reference edges; it never calls finish_layer,
# nexts, feed, flush, a numeral orbit, or any Lean/native verification tool.
with (OUT/'generic_list_paths.bin').open('rb') as generic,(OUT/'full_word_list_paths.bin').open('rb') as restricted:
 def visit(row,target,suffix,retain):
  counts['dfs_calls']+=1
  if row<0:
   assert target[0]==() and target[1] is not None and target[1]%2==0 and 0<=target[1]<=18
   record=bytes(suffix)+(target[1]//2).to_bytes(1,'little')
   assert generic.read(14)==record
   counts['generic_list_paths']+=1
   if retain:
    assert restricted.read(14)==record
    counts['full_word_list_paths']+=1
   return
  for code,source in incoming[row].get(target,[]):
   visit(row-1,source,(code,)+suffix,(source==((15,5),0)) if row==12 else retain)
 visit(12,((11,11),0),(),False)
 assert generic.read()==restricted.read()==b''
assert dict(counts)==report['counts']
for field in ['physical_generator_imports','physical_evaluations','native_processes','ordinary_orbit_evaluations']:
 assert report[field]==0
assert report['full_forward_graph_closed'] is False
receipt={'schema':'p196-r13-independent-terminal-vector-review-v1','status':'PASS_SAVED_DATA_REPLAY_ONLY',
 'at_utc':datetime.now(timezone.utc).isoformat(),'reviewer_sha256':sha(__file__),
 'materializer_sha256':EXPECTED_SCRIPT,'report_sha256':sha(OUT/'report.json'),
 'input_sha256':report['input_sha256'],'views':views,'saved_reference_walk_counts':dict(counts),
 'all_original_refs_preserved_in_order':True,'chronological_13_port_codec_checked':True,
 'restricted_last_input_checked':[[15,5],0],'physical_generator_imports':0,
 'physical_evaluations':0,'ordinary_orbit_evaluations':0,'native_processes':0,
 'scope':'Exact saved-reference path streams, record codec, multiplicities, sorted compressed vectors and report. No physical semantics, new graph search or Lean acceptance is asserted.',
 'seconds':time.monotonic()-started,'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
p=ROOT/'independent_vector_review.json';assert not p.exists();p.write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':receipt['status'],'receipt':str(p),'sha256':sha(p),'seconds':receipt['seconds'],'peak_rss_kib':receipt['peak_rss_kib']}))
