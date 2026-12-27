from pathlib import Path
import hashlib, json, time, os

ROOT=Path('/workspace/scratch/494839441414')
OUT=ROOT/'root_fourth_chosen_lift'/'execution01'
INPUTS={
 'flat':('frontier_third_column_preparation/inputs/flat.json',2976278,'a0fd3a8adf36bf07c884c64c9a7c5f0562887cccd6066e3e958b9cd89dca4826'),
 'left':('frontier_third_column_preparation/inputs/left_rows.json',414,'52929af617e548c86d9d6e682f229cc0cc4379f4c2f857c2d7198bc8b97020f8'),
 'incoming':('root_third_column_execution/RESULT_DATA.json',7068538,'9f8a7dbbad074858104c95614e1ba623382402606885e8e80b492ca05a4ee333'),
 'saved':('root_third79_reopening_execution/RESULT_DATA.json',4769751,'b8dd3cb8f620e52cb9273fbe0f057b97f9970f08b5294d44a6d3f4c448af68e2')}
LIMITS={'seconds':20,'states':240000,'transitions':500000,'result_bytes':67108864}

def pin(b):
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}

def main():
 OUT.mkdir(exist_ok=False)
 started=time.monotonic();inputs={};bindings={}
 for name,(rel,size,digest) in INPUTS.items():
  p=ROOT/rel
  assert p.is_file() and not p.is_symlink(),'regular input '+name
  b=p.read_bytes()
  assert len(b)==size and hashlib.sha256(b).hexdigest()==digest,'input '+name
  bindings[name]={'path':rel,**pin(b)};inputs[name]=json.loads(b)
 (OUT/'INPUT_AUTHENTICATION.json').write_text(json.dumps(bindings,indent=2)+'\n')
 (OUT/'INVOCATION_LOCK.json').write_text(json.dumps({'source':pin(Path(__file__).read_bytes()),'limits':LIMITS,'replay':False},indent=2)+'\n')
 left=inputs['left']
 assert len(left)==8 and all(len(r)==20 and all(0<=x<=18 for x in r) for r in left)
 stages={x['phase']:x['states'] for x in inputs['flat']['source_stages']}
 contexts={x['id']:x for x in inputs['incoming']['incoming_contexts']}
 preimages={x['preimage']:x for x in inputs['incoming']['incoming_preimages']}
 saved=inputs['saved']
 assert saved['complete'] is True and len(saved['future_decisions'])==549
 selected=[x for x in saved['future_decisions'] if x['feasible'] is True]
 assert len(selected)==189 and len(saved['surviving_parameters'])==73
 stats={'states':0,'transitions':0,'full_new_prefix_evaluations':0,'rejected_old_carry':0,'accepted_edges':0,'initial_prefixes':0}
 def budget():
  assert time.monotonic()-started<LIMITS['seconds'],'time resource boundary'
  assert stats['states']<=LIMITS['states'],'state resource boundary'
  assert stats['transitions']<=LIMITS['transitions'],'transition resource boundary'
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
 def new_edge(t,src,eta):
  stats['full_new_prefix_evaluations']+=1
  lo=norm(src,low(t,cut(t)))[0];hi,hout=norm(src[::-1],eta);hi=hi[::-1]
  raw=[lo[i]+(hi[i] if t%2 else (left[t%8][(cut(t)+19)%20]+high(t,cut(t)+20))%10 if i==0 else hi[i-1]) for i in range(len(src))]
  dst=raw[advance(t):]
  checks=[0<=t<240,len(src)>0,all(0<=x<=18 for x in src),all(0<=x<=18 for x in dst),eta in (0,1),hout==high(t,cut(t)),not advance(t) or raw[0]==left[(t+1)%8][cut(t)%20]]
  assert all(checks),'new full physical edge '+str((t,src,eta,checks))
  return dst
 def admissible(l,h,w):return 0<=w<=18 and not(l==1 and h==0 and w==0) and not(l==0 and h==1 and w==18)
 def inlet_witness(l,h,w):
  if l==0:return 10*h+w//2,w%2
  if w==0:return 9,1
  return 10*h+(w-1)//2,(w-1)%2
 results=[];active=None
 try:
  for d in selected:
   active={'preimage':d['preimage'],'future':d['future'],'phase':21};budget()
   a=preimages[d['preimage']];w=d['witness'];ctx=contexts[a['context']];ci=w['incoming_context_index']
   assert w['incoming_context']==a['context'] and ci in a['candidate_indices']
   assert a['parameter']==d['parameter'] and a['old_index']==d['old_index']
   assert all(w[k]==v for k,v in ctx['triples'][ci].items()),'exact incoming occurrence'
   path=[]
   for p in w['path22_to65'][:-1]:
    i,x,y,z=p['state'];path.append({'phase':p['phase'],'prefix':stages[p['phase']][i]+[x,y,z],'old_inward':p['eta']})
   end=w['path22_to65'][-1];i,x,y,z=end['state']
   assert stages[65][i]+[x,y,z]==w['path65_to79'][0]['prefix']
   for p in w['path65_to79']:path.append({'phase':p['phase'],'prefix':p['prefix'],'old_inward':p['inward']})
   assert len(path)==58 and [p['phase'] for p in path]==list(range(22,80))
   assert len(path[0]['prefix'])==15 and path[-1]['prefix']==[8]
   assert all(path[j]['old_inward'] in (0,1) for j in range(57)) and path[-1]['old_inward'] is None
   for j in range(57):assert len(path[j+1]['prefix'])==len(path[j]['prefix'])-advance(22+j)
   extras=[w['extra21_12'],w['extra21_13'],w['extra21_14']];source21=a['row21']+extras
   assert len(source21)==15 and path[0]['prefix']==stages[22][a['old_index']]+[w['x22'],w['y22'],w['z22']]
   l14=norm(extras[:2],a['low21'])[1];l15=norm(extras,a['low21'])[1];h15=w['eta21_15']
   assert l15==norm(source21,low(21,cut(21)))[1]
   assert h15==(w['z22']+l14)%2 and l15==(extras[2]+l14)//10
   initial=[x for x in range(19) if admissible(l15,h15,x)];initial_witnesses=[]
   for x in initial:
    u,eta=inlet_witness(l15,h15,x)
    assert u<=18 and eta<=1 and (u+eta)//10==h15
    assert (u+l15)%10+(u+eta)%10==x
    assert new_edge(21,source21+[u],eta)==path[0]['prefix']+[x]
    initial_witnesses.append({'extra22':x,'source21_extra':u,'inward21':eta});stats['initial_prefixes']+=1
   fronts=[initial];obligations=[];parents=[{}]
   for j in range(57):
    p=path[j];t=p['phase'];active['phase']=t;budget();following={};edges=[]
    stats['states']+=len(fronts[-1])
    for x in fronts[-1]:
     for eta in (0,1):
      stats['transitions']+=1
      if (x+eta)//10!=p['old_inward']:
       edges.append([x,eta,None]);stats['rejected_old_carry']+=1;continue
      target=new_edge(t,p['prefix']+[x],eta)
      assert target[:-1]==path[j+1]['prefix'],'same fixed shorter transition'
      y=target[-1];edges.append([x,eta,y]);stats['accepted_edges']+=1;following.setdefault(y,(x,eta))
    fronts.append(sorted(following));parents.append(following);obligations.append(edges)
   stats['states']+=len(fronts[-1]);budget();terminals=[x for x in fronts[-1] if x in (11,16)]
   lift=None;inlet=None
   if terminals:
    x=terminals[0];reverse=[{'phase':79,'extra':x,'inward':None}]
    for j in range(57,0,-1):
     prev,eta=parents[j][x];reverse.append({'phase':21+j,'extra':prev,'inward':eta});x=prev
    lift=list(reversed(reverse));inlet=next(z for z in initial_witnesses if z['extra22']==x)
   results.append({'preimage':d['preimage'],'future':d['future'],'parameter':d['parameter'],
    'incoming_context':a['context'],'incoming_context_index':ci,'forced_carries':d['carries'],
    'source21':source21,'ports':{'low15':l15,'high15':h15},'old_path':path,
    'initial_witnesses':initial_witnesses,'frontiers':fronts,'obligations':obligations,
    'terminal_extras':terminals,'lifted':bool(terminals),'witness':lift,'inlet_witness':inlet,
    'first_empty_phase':next((22+j for j,f in enumerate(fronts) if not f),None),
    'status':'CHOSEN_TRAJECTORY_LIFT_EXISTS' if terminals else 'NO_LIFT_OF_THIS_CHOSEN_TRAJECTORY'})
   active=None
 except Exception as e:
  result={'schema':'P196.chosen79-fourth-column-lifts.v1','complete':False,
   'status':'INTERRUPTED_NO_UNFINISHED_NEGATIVE_CLAIMS','error':repr(e),'active':active,
   'inputs':bindings,'limits':LIMITS,'stats':stats,'completed':results}
  (OUT/'PARTIAL_RESULT.json').write_text(json.dumps(result,separators=(',',':'))+'\n');raise
 try:
  result={'schema':'P196.chosen79-fourth-column-lifts.v1','complete':True,
   'status':'COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED','inputs':bindings,'limits':LIMITS,'stats':stats,
   'counts':{'selected_decisions':189,'lifted':sum(r['lifted'] for r in results),
    'chosen_path_failures':sum(not r['lifted'] for r in results),'unknown':0},
   'results':results,'elapsed_seconds':time.monotonic()-started,
   'qualification':'Only the recorded positive79 trajectories and their recorded inward bits are lifted. Failed chosen trajectories remain unresolved at original decision/root level. No alternative incoming occurrence or old trajectory is searched. Initial image uses the same source extras and linked ports; terminal second is11 or16. Width>=16 necessary-condition application. No full-cap construction or root exclusion.',
   'old_queries_replayed':0,'incoming_triples_enumerated':0,'Lean_invocations':0,'original_root_exclusions_claimed':0}
  b=(json.dumps(result,separators=(',',':'))+'\n').encode()
  assert len(b)<=LIMITS['result_bytes'],'result boundary'
  with (OUT/'CANDIDATE_RESULT.json').open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
  budget()
  final_observation=time.monotonic()-started
  os.replace(OUT/'CANDIDATE_RESULT.json',OUT/'RESULT_DATA.json')
  print(json.dumps({'result':pin(b),'counts':result['counts'],'stats':stats,'elapsed_seconds':result['elapsed_seconds'],'final_observed_elapsed_seconds':final_observation}))
 except Exception as e:
  partial={'schema':'P196.chosen79-fourth-column-lifts.v1','complete':False,'status':'FINALIZATION_FAILED_UNADOPTED_CANDIDATE','error':repr(e),'active':active,'inputs':bindings,'limits':LIMITS,'stats':stats,'completed':results}
  (OUT/'PARTIAL_RESULT.json').write_text(json.dumps(partial,separators=(',',':'))+'\n');raise

if __name__=='__main__':main()
