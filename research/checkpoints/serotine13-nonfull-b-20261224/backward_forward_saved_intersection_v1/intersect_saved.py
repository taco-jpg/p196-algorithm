"""Saved-byte analysis only; no physical generator, orbit or native import."""
from pathlib import Path
from collections import Counter
import gzip, hashlib, json, resource, sqlite3, struct, time
ROOT=Path(__file__).resolve().parents[1];OUT=Path(__file__).resolve().parent
F=ROOT/'p196_thirteenth_compact_continuation_v1';B=ROOT/'p196_thirteenth_backward_zero_v1'
resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2))
resource.setrlimit(resource.RLIMIT_CPU,(45,45))
started=time.monotonic();sha=lambda b:hashlib.sha256(b).hexdigest();read=lambda p:json.loads(p.read_bytes())
review=read(F/'independent_review/physical_window_2_data_review.json')
manifest=read(F/'physical_window_1/manifest.json')
assert sha((F/'physical_window_1/manifest.json').read_bytes())==review['manifest_sha256']
assert sha((F/'physical_window_1/report.json').read_bytes())==review['report_sha256']
streams={n:bytearray((F/'identity_base'/n).read_bytes()) for n in ['nodes13.bin','edges13.bin','parents13.bin','depths13.bin']}
nodes_raw,edges_raw,parents_raw,depths_raw=(streams[n] for n in ['nodes13.bin','edges13.bin','parents13.bin','depths13.bin'])
assert len(nodes_raw)==169933*14
EDGE=struct.Struct('<IIBB')
for seq in range(1,manifest['sequence']+1):
 row=read(F/'physical_window_1/journal'/f'{seq:08d}.json')
 for event in row['events']:
  if event['op']=='edge':
   a,b,x,y=(event[k] for k in ['source','target','input','output']);edge=EDGE.pack(a,b,x,y);edges_raw.extend(edge)
   if event['created']:
    assert b==len(nodes_raw)//14
    key=bytes.fromhex(event['key']);assert len(key)==14
    nodes_raw.extend(key);parents_raw.extend(edge)
    depths_raw.extend(struct.pack('<I',struct.unpack_from('<I',depths_raw,a*4)[0]+1))
for data,key in [(nodes_raw,'node_stream_sha256'),(edges_raw,'ordered_edge_stream_sha256'),(parents_raw,'parents_sha256'),(depths_raw,'depths_sha256')]:assert sha(data)==review[key],key
nodes=[bytes(nodes_raw[i:i+14]) for i in range(0,len(nodes_raw),14)]
depths=[x[0] for x in struct.iter_unpack('<I',depths_raw)];assert len(nodes)==169956
snap=B/'closed_database_snapshots/window0003.sqlite3.gz';meta=read(snap.with_name(snap.name+'.json'));packed=snap.read_bytes()
assert sha(packed)==meta['gzip_sha256']=='f4e5bf1287b8d1113cd82330fcf46605487639ae437e4dab95cd439a9cbd953e'
data=gzip.decompress(packed)
assert len(data)==meta['database_bytes'] and sha(data)==meta['database_sha256']=='109beb2084bcb4a8e9f8e052fd226e1e8d4ae62dd03d6037c1c83cc3194b07be'
assert data[:16]==b'SQLite format 3\x00' and data[18:20]==b'\x02\x02'
memory_image=data[:18]+b'\x01\x01'+data[20:]
transport={'original_sha256':sha(data),'memory_image_sha256':sha(memory_image),'only_changed_header_offsets':[18,19],'from':[2,2],'to':[1,1],'purpose':'Read the already checkpointed SQLite pages with deserialize; only private in-memory journal-version header bytes differ. Original snapshot bytes remain unchanged.'}
db=sqlite3.connect(':memory:');db.deserialize(memory_image);db.execute('PRAGMA query_only=ON')
del data,memory_image,packed
back={bytes(r[1]):r for r in db.execute('SELECT id,ports,root_id,centre_digit,depth,parent,parent_answer,parent_input,complete FROM nodes')}
matches=[]
for i,key in enumerate(nodes):
 if not 2<=key[-1]<=6:continue
 hit=back.get(key[:13])
 if hit is not None:matches.append({'forward_id':i,'backward_id':hit[0],'ports_hex':key[:13].hex(),'grammar':key[-1],'forward_minimum_depth':depths[i],'backward_minimum_depth':hit[4],'representative_zero_length':depths[i]-2+hit[4],'representative_terminal_digit':hit[3],'root_id':hit[2]})
matches.sort(key=lambda x:(x['representative_zero_length'],x['forward_id'],x['backward_id']))
body=(json.dumps(matches,separators=(',',':'))+'\n').encode();(OUT/'matches.json.gz').write_bytes(gzip.compress(body,mtime=0))
receipt={'status':'SAVED_PORT_INTERSECTION_ONLY_NOT_A_P196_VERDICT','forward_checkpoint':'7772b41148829a00435d0832e2d86ce57939c178','backward_checkpoint':'8192c1e63a6f083dccdd4c8ed63529ff848219c6','forward_nodes':len(nodes),'backward_nodes':len(back),'forward_node_stream_sha256':sha(nodes_raw),'forward_edges_sha256':sha(edges_raw),'backward_snapshot_sha256':meta['database_sha256'],'exact_port_matches':len(matches),'matches_by_grammar':dict(Counter(x['grammar'] for x in matches)),'matches_by_total_representative_zero_length':dict(Counter(x['representative_zero_length'] for x in matches)),'matching_forward_nodes':len({x['forward_id'] for x in matches}),'matching_backward_nodes':len({x['backward_id'] for x in matches}),'matches_json_sha256':sha(body),'matches_gzip_sha256':sha((OUT/'matches.json.gz').read_bytes()),'first_matches':matches[:8],'limitation':'Partial graph intersection only. Minimum distances are not maximum walk lengths. A match requires labelled-path and residue review; no arbitrary-width exclusion or original196 witness is asserted.','physical_queries':0,'native_processes':0,'orbit_evaluations':0,'elapsed_seconds':time.monotonic()-started,'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
receipt['sqlite_memory_transport']=transport
(OUT/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
