"""New cap24 mask analysis of saved edges only; no physical or orbit196 query."""
from pathlib import Path
from collections import deque
from array import array
import datetime,gc,gzip,hashlib,json,resource,sys,time
ROOT=Path(__file__).resolve().parent
OLD=ROOT.parent/'p196_thirteenth_center_continuation2'
OUT=ROOT/'result'
N,M,CAP=169933,266304,24
CLOSINGS=[(34834,0),(34862,5),(34900,7),(34932,2),(169932,7)]
INPUT_SHA='4a43278dbc7b4d6932b3f3b65141f1b47c2a0247e64fc8faacb877a89be3598a'
sha=lambda b:hashlib.sha256(b).hexdigest()
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def put(name,obj):
 p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(obj,indent=2)+'\n');return p
def rec(p):return {'name':str(p.relative_to(ROOT)),'bytes':p.stat().st_size,'sha256':sha(p.read_bytes())}
def gzjson(name,obj):
 p=OUT/name;p.write_bytes(gzip.compress((json.dumps(obj,separators=(',',':'))+'\n').encode(),mtime=0));return rec(p)
def masks_file(name,vals):
 p=OUT/name;a=array('H',vals)
 if sys.byteorder!='little':a.byteswap()
 p.write_bytes(gzip.compress(a.tobytes(),mtime=0));return rec(p)
def main():
 OUT.mkdir(exist_ok=True);assert not (OUT/'started.json').exists(),'No automatic repeated analysis'
 start=time.monotonic();put('started.json',{'started_at_utc':utc(),'script_sha256':sha(Path(__file__).read_bytes()),'input_commit':'064ce0b3593c70795a014b17b57978b7389e6d17','cap':CAP,'native_processes':0,'physical_generations':0})
 prior_bytes=(OLD/'result/report.json').read_bytes();assert sha(prior_bytes)=='0a3dbfcea47bcc4c466233d1a65c220de2c55f5790cb252d4685940851e4164c'
 prior=json.loads(prior_bytes);assert (prior['physical_states'],prior['physical_edges'])==(N,M)
 assert [(x['node'],d) for x in prior['closing_nodes'] for d in x['digits']]==CLOSINGS
 raw=(OLD/'result/edges.json.gz').read_bytes();assert sha(raw)==INPUT_SHA
 records=json.loads(gzip.decompress(raw));assert len(records)==M
 src=array('I');dst=array('I');labels=array('B');emitted=array('B');head=array('i',[-1])*N;previous=array('i',[-1])*M
 for i,e in enumerate(records):
  u,v,a,y=e['from'],e['to'],e['input'],e['output'];assert 0<=u<N and 0<=v<N and 0<=a<19
  src.append(u);dst.append(v);labels.append(a);emitted.append(y);previous[i]=head[v];head[v]=i
 del records,raw;gc.collect()
 core=bytearray(N);todo=deque()
 for v,d in CLOSINGS:core[v]=1;todo.append(v)
 while todo:
  v=todo.popleft();ei=head[v]
  while ei!=-1:
   u=src[ei]
   if not core[u]:core[u]=1;todo.append(u)
   ei=previous[ei]
 ids=[i for i in range(N) if core[i]];K=len(ids);assert core[0];local=array('i',[-1])*N
 for j,i in enumerate(ids):local[i]=j
 ce=array('I',[i for i in range(M) if core[src[i]] and core[dst[i]]]);E=len(ce)
 assert all(not core[dst[i]] or core[src[i]] for i in range(M))
 outs=[[] for _ in range(K)];ins=[[] for _ in range(K)]
 for i in ce:outs[local[src[i]]].append(i);ins[local[dst[i]]].append(i)
 files=[gzjson('core_nodes.json.gz',ids),gzjson('core_edges.json.gz',[[int(i),int(src[i]),int(dst[i]),int(labels[i]),int(emitted[i])] for i in ce])]
 info={'global_nodes':N,'global_edges':M,'core_nodes':K,'core_edges':E,'initial_core_node':int(local[0]),'closings':[{'physical_node':v,'core_node':int(local[v]),'centre_digit':d,'accepting_residue':(-d)%11} for v,d in CLOSINGS],'reverse_closed_over_every_saved_edge':True,'files':files}
 put('core_report.json',info);print(json.dumps({'phase':'core','nodes':K,'edges':E,'seconds':time.monotonic()-start}),flush=True)
 transforms=[]
 for a in range(11):
  table=array('H',[0])*2048
  for mask in range(1,2048):
   bit=mask&-mask;r=bit.bit_length()-1;table[mask]=table[mask^bit]|(1<<((-r-a)%11))
  transforms.append(table)
 masks=array('H',[0])*K;masks[local[0]]=1;layers=[masks];layer_records=[]
 for depth in range(CAP+1):
  if depth:
   nxt=array('H',[0])*K
   for ei in ce:
    m=masks[local[src[ei]]]
    if m:nxt[local[dst[ei]]]|=transforms[labels[ei]%11][m]
   masks=nxt;layers.append(masks)
  file=masks_file(f'layer_{depth:03d}.u16le.gz',masks)
  accepted=[{'physical_node':v,'core_node':int(local[v]),'residue':(-d)%11,'centre_digit':d} for v,d in CLOSINGS if masks[local[v]]&(1<<((-d)%11))]
  row={'depth':depth,'reachable_nodes':sum(bool(x) for x in masks),'reachable_residue_states':sum(x.bit_count() for x in masks),'accepted_closings_at_exact_depth':accepted,'file':file};layer_records.append(row);put('layers_progress.json',layer_records)
  print(json.dumps({'phase':'exact_layer',**{k:v for k,v in row.items() if k!='file'}}),flush=True)
 hit=(layer_records[-1]['accepted_closings_at_exact_depth'] or [None])[0]
 sat=array('H',masks);pending=array('H',masks);queued=bytearray(K);queue=deque()
 for i,m in enumerate(masks):
  if m:queue.append(i);queued[i]=1
 parent_state=array('i',[-1])*(11*K);parent_edge=array('i',[-1])*(11*K)
 for i,m in enumerate(masks):
  for r in range(11):
   if m&(1<<r):parent_state[i*11+r]=-2
 updates=processed_nodes=processed_edges=0;interrupted=None
 accepting={int(local[v]):((-d)%11,d,v) for v,d in CLOSINGS}
 while queue and hit is None:
  u=queue.popleft();queued[u]=0;delta=pending[u];pending[u]=0;processed_nodes+=1
  for pos,ei in enumerate(outs[u]):
   processed_edges+=1;v=local[dst[ei]];a=labels[ei];fresh=transforms[a%11][delta]&~sat[v]
   if not fresh:continue
   sat[v]|=fresh;updates+=fresh.bit_count()
   for r in range(11):
    if fresh&(1<<r):
     rp=(-r-a)%11;assert delta&(1<<rp);parent_state[v*11+r]=u*11+rp;parent_edge[v*11+r]=ei
   pending[v]|=fresh
   if not queued[v]:queue.append(v);queued[v]=1
   if v in accepting:
    r,d,physical=accepting[v]
    if fresh&(1<<r):hit={'physical_node':physical,'core_node':int(v),'residue':r,'centre_digit':d};interrupted={'core_node':int(u),'next_out_edge_offset':pos+1,'remaining_delta_mask':int(delta)};break
 files+=[masks_file('saturated_masks.u16le.gz',sat),masks_file('saturation_pending.u16le.gz',pending),gzjson('saturation_queue.json.gz',list(queue))]
 def back_exact(v,r,depth):
  back=[]
  for d in range(depth,0,-1):
   found=False
   for ei in ins[v]:
    u=local[src[ei]];rp=(-r-labels[ei])%11
    if layers[d-1][u]&(1<<rp):back.append(int(ei));v=u;r=rp;found=True;break
   assert found,'Exact-layer parent missing'
  assert ids[v]==0 and r==0
  return list(reversed(back))
 candidate=None
 if hit is not None:
  v,r=hit['core_node'],hit['residue'];index=v*11+r;suffix=[]
  while parent_state[index]>=0:
   suffix.append(int(parent_edge[index]));index=parent_state[index]
  assert parent_state[index]==-2
  path=back_exact(index//11,index%11,CAP)+list(reversed(suffix));node=0;residue=0
  for ei in path:
   assert src[ei]==node;node=int(dst[ei]);residue=(-residue-int(labels[ei]))%11
  assert node==hit['physical_node'] and residue==hit['residue'] and len(path)>=CAP
  half=[int(labels[ei]) for ei in path];assert [int(emitted[ei]) for ei in path]==[11,11]+[0]*(len(path)-2)
  record={'hit':hit,'length':len(path),'m':len(path)-2,'edge_ids':path,'physical_path':[{'edge_id':ei,'from':int(src[ei]),'to':int(dst[ei]),'input':int(labels[ei]),'output':int(emitted[ei])} for ei in path],'source_half':half}
  put('qualifying_saved_path.json',record);candidate=evaluate_candidate(record,hit['centre_digit']);put('candidate.json',candidate)
 else:
  assert not queue
  assert all(transforms[labels[ei]%11][sat[local[src[ei]]]] & ~sat[local[dst[ei]]] == 0 for ei in ce)
  assert all(not (sat[local[v]] & (1<<((-d)%11))) for v,d in CLOSINGS)
 put('saturation_status.json',{'accepted':hit,'complete_fixed_point':hit is None,'new_residue_bits':updates,'processed_queue_nodes':processed_nodes,'processed_core_edges':processed_edges,'remaining_queue_nodes':len(queue),'interrupted':interrupted,'total_saturated_bits':sum(x.bit_count() for x in sat)})
 if hit is not None:
  for name,data in [('parent_state',parent_state),('parent_edge',parent_edge)]:
   if sys.byteorder!='little':data.byteswap()
   p=OUT/(name+'.i32le.gz');p.write_bytes(gzip.compress(data.tobytes(),mtime=0));files.append(rec(p))
 report={'status':'QUALIFYING_SAVED_CAP24_PATH_FOUND' if hit else 'NO_ACCEPTING_CAP24_PATH_IN_CURRENT_SAVED_GRAPH','verification':'DATA_ANALYSIS_ONLY_LEAN_CERTIFICATE_PENDING','finished_at_utc':utc(),'seconds':time.monotonic()-start,'input_commit':'064ce0b3593c70795a014b17b57978b7389e6d17','input_edges_sha256':INPUT_SHA,'global_physical_nodes':N,'global_physical_edges':M,'unexpanded_physical_nodes':52907,'coaccessible_core_nodes':K,'coaccessible_core_edges':E,'exact_layers':25,'cap':CAP,'minimum_m':22,'saturation_new_bits':updates,'saturation_complete':hit is None,'accepted_path':hit,'candidate_m':candidate['m'] if candidate else None,'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'physical_graph_closed':False,'actual196_membership_claimed':False,'new_physical_transitions':0,'inverse_queries':0,'old_augmentation_replays':0,'original196_orbit_evaluations':0,'new_ordinary_candidate_evaluations':1 if hit else 0,'native_processes':0,'large_port_state_nodes_loaded':False,'script_sha256':sha(Path(__file__).read_bytes()),'files':files}
 put('report.json',report);print(json.dumps(report),flush=True)
def evaluate_candidate(record,digit):
 """One NEW ordinary candidate only; no original196 orbit evaluation."""
 half=record['source_half'];low=[min(a,9) for a in half]
 if half[0]-low[0]==0:low[0]-=1
 high=[a-b for a,b in zip(half,low)];digits=low+[digit]+list(reversed(high));seed=sum(a*10**i for i,a in enumerate(digits));values=[seed]
 for _ in range(14):values.append(values[-1]+int(str(values[-1])[::-1]))
 widths=[len(str(n)) for n in values];carries=[widths[i+1]-widths[i] for i in range(14)]
 columns=[[int(a)+int(b) for a,b in zip(str(n)[::-1],str(n))] for n in values];normalization=[];output=[]
 for row in columns[:-1]:
  cs=[0];ds=[]
  for a in row:ds.append((a+cs[-1])%10);cs.append((a+cs[-1])//10)
  if cs[-1]:ds.append(cs[-1])
  normalization.append(cs);output.append([a+b for a,b in zip(ds,reversed(ds))])
 old=json.loads((OLD/'result/witness.json').read_text());m=len(half)-2;target=[11,11]+[0]*m+[11,11];pal=[i for i,n in enumerate(values) if str(n)==str(n)[::-1]]
 checks={'minimum_m22':m>=22,'canonical_source_width':0<digits[-1]<=9 and widths[0]==2*m+5,'source_word_exact':columns[0]==half+[2*digit]+list(reversed(half)),'all_full_joins':output==columns[1:],'original13_clock_plus_final_carry':[0,1,0,0,1,0,0,0,1,1,0,0,0,1]==carries,'all_original_carries':all(normalization[i][-1]==carries[i] for i in range(14)),'all_mod11_zero':all(n%11==0 for n in values),'shifted_mod9_matches_saved_original_sequence':[n%9 for n in values]==old['residues_mod9'],'full_final_B_word':columns[13]==target+[0]+target[::-1],'current_width':widths[13]==2*m+9,'next_palindrome':14 in pal,'first_palindrome_at14':bool(pal and pal[0]==14)}
 return {'status':'ONE_NEW_ORDINARY_CONTROL_PENDING_LEAN','seed':str(seed),'m':m,'source_half':half,'source_center':2*digit,'source_digits_little_endian':digits,'orbit':[str(n) for n in values],'widths':widths,'carries':carries,'coefficient_rows':columns,'normalization_carries':normalization,'normalized_output_columns':output,'residues_mod11':[n%11 for n in values],'residues_mod9':[n%9 for n in values],'palindrome_indices':pal,'first_palindrome_index':pal[0] if pal else None,'checks':checks,'all_recorded_checks_pass':all(checks.values()),'actual196_membership_claimed':False,'original196_orbit_evaluations':0,'saved_mod9_comparison_sha256':sha((OLD/'result/witness.json').read_bytes()),'ordinary_candidate_evaluations':1}
if __name__=='__main__':main()
