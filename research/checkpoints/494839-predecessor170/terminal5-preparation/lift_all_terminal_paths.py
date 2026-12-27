from pathlib import Path
import hashlib,json,time,os

ROOT=Path('/workspace/scratch/494839441414')
HERE=ROOT/'root_terminal_five_lift';OUT=HERE/'execution01'
INPUTS={
 'shorter':('semantic_terminal79_execution/RESULT_DATA.json',7344206,'7f31bd720f86573144895b7e17979d79910b9e44a3e483fa8b08eaa2ce468d62'),
 'left':('frontier_third_column_preparation/inputs/left_rows.json',414,'52929af617e548c86d9d6e682f229cc0cc4379f4c2f857c2d7198bc8b97020f8')}
LIMITS={'seconds':20,'states':5000,'transitions':10000,'result_bytes':67108864}
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}

def main():
 OUT.mkdir(exist_ok=False);started=time.monotonic();data={};bindings={}
 for name,(rel,size,digest) in INPUTS.items():
  p=ROOT/rel;assert p.is_file() and not p.is_symlink();b=p.read_bytes()
  assert len(b)==size and hashlib.sha256(b).hexdigest()==digest
  data[name]=json.loads(b);bindings[name]={'path':rel,**pin(b)}
 (OUT/'INPUT_AUTHENTICATION.json').write_text(json.dumps(bindings,indent=2)+'\n')
 (OUT/'INVOCATION_LOCK.json').write_text(json.dumps({'source':pin(Path(__file__).read_bytes()),'limits':LIMITS,'query_replay':False},indent=2)+'\n')
 old=data['shorter'];left=data['left'];layers=old['layers']
 assert old['complete'] and old['forward_complete'] and old['stopped'] is None and old['active'] is None
 assert len(old['roots'])==6859 and sum(r['feasible'] for r in old['roots'])==45
 assert len(layers)==15 and [l['phase'] for l in layers]==list(range(65,80))
 assert len(left)==8 and all(len(r)==20 and all(0<=x<=18 for x in r) for r in left)
 oldlive={l['phase']:[i for i,v in enumerate(l['live']) if v] for l in layers}
 assert [len(oldlive[t]) for t in range(65,80)]==[45,64,9,9,7,7,2,2,1,1,1,1,1,1,1]
 for l in layers:
  assert len(l['rows'])==len(l['live'])==len(l['chosen'])
  assert len(l['obligations'])==(0 if l['phase']==79 else 2*len(l['rows']))
  for i in oldlive[l['phase']]:
   assert len(l['rows'][i])==4-((l['phase']-1)//4-16)
   if l['phase']<79:
    for c in (0,1):
     e=l['obligations'][2*i+c];assert e['source_index']==i and e['inward']==c
     if e['partial_edge'] and e['target_head_guard']:
      assert 0<=e['target_index']<len(layers[l['phase']-64]['rows'])
      assert e['target']==layers[l['phase']-64]['rows'][e['target_index']]
 stats={'new_states':0,'new_transition_choices':0,'new_full_prefix_evaluations':0,'old_edge_rejections_reused':0,'old_target_negatives_reused':0,'accepted_long_edges':0}
 def budget():
  assert time.monotonic()-started<LIMITS['seconds'],'time boundary'
  assert stats['new_states']<=LIMITS['states'] and stats['new_transition_choices']<=LIMITS['transitions'],'state/transition boundary'
 def norm(xs,c):
  ds=[]
  for x in xs:ds.append((x+c)%10);c=(x+c)//10
  return ds,c
 def cut(t):return (t+3)//4
 def advance(t):return 1 if t%4==0 else 0
 def low(t,j):
  r=left[t%8];return norm(r[:j%20],norm(r+r,0)[1])[1]
 def high(t,j):
  r=left[t%8];rr=r[::-1];return norm(r[j%20:][::-1],norm(rr+rr,0)[1])[1]
 def longer_edge(t,src,eta):
  stats['new_full_prefix_evaluations']+=1
  lo=norm(src,low(t,cut(t)))[0];hi,hout=norm(src[::-1],eta);hi=hi[::-1]
  raw=[lo[i]+(hi[i] if t%2 else (left[t%8][(cut(t)+19)%20]+high(t,cut(t)+20))%10 if i==0 else hi[i-1]) for i in range(len(src))]
  dst=raw[advance(t):]
  checks=[0<=t<240,len(src)>0,all(0<=x<=18 for x in src),all(0<=x<=18 for x in dst),eta in (0,1),hout==high(t,cut(t)),not advance(t) or raw[0]==left[(t+1)%8][cut(t)%20]]
  assert all(checks),'new full-prefix edge invariant'
  return dst
 output={};lookup={};edge_lookup={};active=None;states=[];edges=[]
 try:
  for t in range(79,64,-1):
   layer=layers[t-65];states=[];edges=[];table={};active={'phase':t,'old_row':None,'extra':None};budget()
   for i in oldlive[t]:
    p=layer['rows'][i]
    for x in range(19):
     active={'phase':t,'old_row':i,'extra':x};stats['new_states']+=1;budget();chosen=None
     if t==79:live=p+[x] in ([8,11],[8,16])
     else:
      live=False
      for eta in (0,1):
       stats['new_transition_choices']+=1;oldcarry=(x+eta)//10;e=layer['obligations'][2*i+oldcarry]
       edge={'old_source':i,'extra':x,'inward':eta,'old_inward':oldcarry,'old_obligation_index':2*i+oldcarry}
       if not(e['partial_edge'] and e['target_head_guard']):
        edge['status']='INHERITED_SHORT_EDGE_REJECTED';stats['old_edge_rejections_reused']+=1
       elif not layers[t-64]['live'][e['target_index']]:
        edge['status']='INHERITED_SHORT_TARGET_NEGATIVE';edge['old_target']=e['target_index'];stats['old_target_negatives_reused']+=1
       else:
        target=longer_edge(t,p+[x],eta);assert target[:-1]==e['target'],'identical shorter edge'
        j=e['target_index'];y=target[-1];assert (j,y) in lookup[t+1]
        child=lookup[t+1][j,y];edge.update(status='COMPLETE_LONG_EDGE',old_target=j,target_extra=y,target_live=child['live'])
        stats['accepted_long_edges']+=1
        if child['live'] and chosen is None:live=True;chosen=eta
       edges.append(edge);edge_lookup[t,i,x,eta]=edge
     state={'old_index':i,'extra':x,'prefix':p+[x],'live':live,'chosen':chosen};states.append(state);table[i,x]=state
   output[t]={'phase':t,'states':states,'obligations':edges};lookup[t]=table
  active=None;roots=[];witnesses=[]
  for i in oldlive[65]:
   assert old['roots'][i]['feasible'] and old['roots'][i]['prefix']==layers[0]['rows'][i]
   for x in range(19):
    state=lookup[65][i,x];roots.append({'old_root_index':i,'extra':x,'prefix':state['prefix'],'feasible':state['live']})
    if state['live']:
     j,y=i,x;path=[]
     for t in range(65,80):
      st=lookup[t][j,y];eta=st['chosen'];path.append({'phase':t,**st})
      if t<79:
       edge=edge_lookup[t,j,y,eta]
       assert edge['status']=='COMPLETE_LONG_EDGE' and edge['target_live'];j,y=edge['old_target'],edge['target_extra']
     witnesses.append({'old_root_index':i,'extra':x,'path':path})
  budget();assert len(roots)==855 and stats['new_states']==2888 and stats['new_transition_choices']==5738
  result={'schema':'P196.terminal65-all-paths-fifth-coefficient.v1','status':'COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED','complete':True,'inputs':bindings,'limits':LIMITS,'stats':stats,'counts':{'old_roots_reused_negative':6814,'old_positive_roots':45,'new_roots':855,'positive':sum(r['feasible'] for r in roots),'negative':sum(not r['feasible'] for r in roots),'unknown':0},'roots':roots,'layers':[output[t] for t in range(65,80)],'witnesses':witnesses,'elapsed_seconds':time.monotonic()-started,'qualification':'Complete one-extra-coefficient refinement of all45 shorter positive phase65 prefixes, retaining both inward alternatives and all compatible paths. Other6814 shorter roots remain negative by the original complete table. Terminal79 prefix must be[8,11]or[8,16]. This is finite necessary-condition evidence only, not cap realization or a global P196 claim. Actual coverage and Lean verification remain required.','old_terminal_census_replays':0,'incoming_enumerations':0,'old_edge_predicate_evaluations':0,'Lean_invocations':0}
  raw=(json.dumps(result,separators=(',',':'))+'\n').encode();assert len(raw)<=LIMITS['result_bytes']
  with (OUT/'CANDIDATE_RESULT.json').open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
  budget();observed=time.monotonic()-started;os.replace(OUT/'CANDIDATE_RESULT.json',OUT/'RESULT_DATA.json')
  print(json.dumps({'result':pin(raw),'counts':result['counts'],'stats':stats,'final_observed_seconds':observed}))
 except BaseException as e:
  partial={'schema':'P196.terminal65-all-paths-fifth-coefficient.v1','complete':False,'status':'INTERRUPTED_NO_UNFINISHED_NEGATIVE_CLAIMS','error':repr(e),'active':active,'inputs':bindings,'limits':LIMITS,'stats':stats,'completed_layers':[output[t] for t in sorted(output)],'current_partial_layer':{'phase':active['phase'] if active else None,'completed_states':states,'observed_obligations':edges}}
  (OUT/'PARTIAL_RESULT.json').write_text(json.dumps(partial,separators=(',',':'))+'\n');raise

if __name__=='__main__':main()
