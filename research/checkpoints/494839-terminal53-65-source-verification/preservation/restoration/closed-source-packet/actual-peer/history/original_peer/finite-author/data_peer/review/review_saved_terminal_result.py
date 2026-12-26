#!/usr/bin/env python3
"""Review retained records and their immediate equations; no search or query call."""
from pathlib import Path
from collections import Counter
import json,hashlib,time
ROOT=Path("/workspace/scratch/494839441414/frontier_terminal65_negative_certificate")
ORIGINAL=Path('/workspace/scratch/494839441414/root_third_terminal65_execution')
def pin(b):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def main():
 if (ROOT/'DATA_REVIEW.json').exists():raise RuntimeError("review output already exists")
 start=time.monotonic();checks=Counter()
 def ck(kind,ok,detail=None):
  checks[kind]+=1
  if not ok:raise RuntimeError(kind+": "+repr(detail))
 bd=json.loads((ROOT/'DATA_REVIEW_BOUNDARY.json').read_text())
 index=json.loads((ROOT/'ORIGINAL_CUSTODY_INDEX.json').read_text())
 ck("custody index pin",pin((ROOT/'ORIGINAL_CUSTODY_INDEX.json').read_bytes())==bd["original_index"])
 docs={}
 for r in index["files"]:
  b=(ORIGINAL/r["path"]).read_bytes()
  ck("all13 original full bytes",pin(b)=={k:r[k]for k in ['git_blob','bytes','sha256']},r["path"])
  docs[r["path"]]=json.loads(b) if r["path"].endswith('.json') else b.decode()
 result=docs['RESULT_DATA.json'];execution=docs['EXECUTION_RECEIPT.json'];host=docs['HOST_RECEIPT.json'];auth=docs['INPUT_AUTHENTICATION.json']
 inv=execution['invocation_id']
 for n in ['HOST_ATTEMPT_STARTED.json','INVOCATION_LOCK.json','QUERY_STARTED.json','INPUT_AUTHENTICATION.json','HOST_RECEIPT.json']:
  ck("same original invocation",docs[n]['invocation_id']==inv,n)
 ck("original child pid and process group",docs["HOST_CHILD_STARTED.json"]["pid"]==auth["process"]["pid"] and docs["HOST_CHILD_STARTED.json"]["process_group"]==auth["process"]["pid"])
 ck("single complete original invocation",host['mathematical_invocations']==host['mathematical_invocation_upper_bound']==1 and host['retry_allowed'] is False and execution['new_mathematical_invocations']==1)
 ck("host outcome",host['exit_code']==0 and host['kill_reason'] is None and host['host_error'] is None and host['verification_error'] is None and host['original_result_raw_verified'])
 ck("original resource bounds",host['through_child_exit_seconds']<=60 and host['rss_observation']['maximum_reported_VmHWM_bytes']<=2147483648 and index['files'][9]['bytes']<=134217728)
 ck("bound current source",execution['program']==index['program']==auth['program']==bd['program'])
 ck("bound exact boundary",execution['boundary']==index['boundary']==auth['boundary']==bd['query_boundary'])
 ck("complete original result",result['complete'] is True and result['stopped'] is None and execution['complete'] is True)
 ck("no middle profiles",result['middle_guards'] is None and auth['no_middle_profile_assumptions'] is True)
 ck("exact original result identity",execution['original_result']==next(r for r in index['files']if r['path']=='RESULT_DATA.json'))
 ck("count receipts agree",result['counts']==execution['counts']==index['counts'])
 stdout=json.loads(docs['STDOUT.txt']);ck("original stdout counts",stdout['counts']==result['counts'])
 ck("empty original stderr",docs['STDERR.txt']=="")
 for r in host['artifacts']:ck("host original artifact pin",r==next(x for x in index['files']if x['path']==r['path']),r['path'])
 data={}
 for r in auth['inputs']:
  b=Path(r['path']).read_bytes();ck("original full input pin",pin(b)==r['pin'],r['argument']);data[r['argument']]=json.loads(b)
 flat,left,third=data['flat'],data['leftRows'],data['third']
 stages={s['phase']:s for s in flat['source_stages']if 53<=s['phase']<=65}
 outgoing={t:{(i,c):j for i,c,j in stages[t+1]['edges']}for t in range(53,65)}
 expected=[]
 for i,x,y,v,p,w in next(s for s in third['levels']if s['phase']==53)['entries']:
  expected.extend([[i,x,y,z]for z in range(19)if v&(1<<z)])
 ck("all219 original terminal keys",[r['root']for r in result['roots']]==sorted(expected))
 levels={s['phase']:s['entries']for s in result['levels']}
 ck("all13 recorded levels",sorted(levels)==list(range(53,66)))
 memos={};lineage=[];physical={}
 for t,entries in levels.items():
  m={};n=4-(t-53)//4
  ck("sorted memo keys",[r[:4]for r in entries]==sorted(r[:4]for r in entries),t)
  for pos,r in enumerate(entries):
   ck("complete seven-field memo",len(r)==7,[t,pos])
   i,x,y,z,live,eta,reason=r;key=(i,x,y,z)
   ck("unique bounded memo key",key not in m and 0<=i<len(stages[t]['states']) and all(isinstance(a,int) and 0<=a<=18 for a in[x,y,z])and live in[0,1],[t,pos])
   m[key]=r;q=stages[t]['states'][i]+[x,y,z]
   ck("full physical prefix length",len(q)==n+3,[t,pos])
   ck("memo reason and witness bit",(t==65 and live==1 and eta==-1 and reason=='terminal65_no_outgoing_condition')or(t<65 and ((live==1 and eta in[0,1]and reason=='coherent_successor')or(live==0 and eta==-1 and reason=='no_coherent_successor'))),[t,pos])
   k=(t,tuple(q));old=physical.get(k)
   ck("physical aliases have same classification",old is None or old==(live,eta),[t,pos])
   physical[k]=(live,eta);lineage.append([t,pos,i,x,y,z,live,eta,q])
  memos[t]=m
 def norm(xs,c):
  ds=[]
  for x in xs:ds.append((x+c)%10);c=(x+c)//10
  return ds,c
 def lr(t):return left[t%8]
 def cut(t):return(t+3)//4
 def lo(t):
  r=lr(t);return norm(r[:cut(t)%20],norm(r+r,0)[1])[1]
 def hi(t,j):
  r=lr(t);rv=r[::-1];return norm(r[j%20:][::-1],norm(rv+rv,0)[1])[1]
 def hdigit(t,j):return(lr(t)[j%20]+hi(t,j+1))%10
 def raw(t,q,c):
  l=norm(q,lo(t))[0];h=norm(q[::-1],c)[0][::-1]
  return[l[j]+(h[j]if t%2 else hdigit(t,cut(t)+19)if j==0 else h[j-1])for j in range(len(q))]
 def head(t):return lr(t)[cut(t)%20]
 edges=[];attempts=missing=terminal=0;pos=neg=0
 for t,entries in levels.items():
  for k,r in enumerate(entries):
   i,x,y,z,live,choice,reason=r
   pos+=live;neg+=1-live
   if t==65:terminal+=1;continue
   q=stages[t]['states'][i]+[x,y,z];ad=int(t%4==0);next_n=len(stages[t+1]['states'][0])
   for eta in range(choice+1 if live else 2):
    attempts+=1
    carry=norm([z,y,x],eta)[1];out=raw(t,q,eta);target=out[ad:]
    physical_ok=norm(q[::-1],eta)[1]==hi(t,cut(t))and(not ad or out[0]==lr((t+1)%240)[cut(t)%20])
    head_ok=target[0]==head(t+1)
    j=outgoing[t].get((i,carry))
    ck("complete recorded base edge rejection",(j is not None)==(physical_ok and head_ok),[t,k,eta])
    if j is None:
     missing+=1;ck("missing link is full physical or head rejection",not physical_ok or not head_ok,[t,k,eta])
     dest=None
    else:
     ck("same exact target base prefix",target[:next_n]==stages[t+1]['states'][j],[t,k,eta])
     dest=(j,*target[next_n:]);ck("stored target key has three extras",len(dest)==4,[t,k,eta])
     nxt=memos[t+1].get(dest);ck("recorded target is retained",nxt is not None,[t,k,eta,dest])
     expected_live=1 if live and eta==choice else 0
     ck("recorded branch classification",nxt[4]==expected_live,[t,k,eta,dest])
    edges.append([t,k,eta,carry,j,list(dest)if dest is not None else None,target,int(physical_ok),int(head_ok)])
 ck("all8227 recorded states",sum(map(len,levels.values()))==result['counts']['entered_states']==result['counts']['completed_states']==8227)
 ck("all13 positive states",pos==13 and neg==8214 and terminal==1)
 ck("exact recorded attempt count",attempts==result['counts']['transition_attempts']==16441)
 ck("exact recorded missing-edge count",missing==result['counts']['missing_base_edges']==5288)
 ck("exact cache reuse accounting",219+attempts-missing-8227==result['counts']['cache_hits']==3145)
 for r in result['roots']:
  key=tuple(r['root']);m=memos[53].get(key);ck("original root classification matches memo",m is not None and bool(m[4])==r['feasible'],r['root'])
  if not r['feasible']:ck("negative root has no positive witness",r['witness'] is None,r['root']);continue
  w=r['witness'];ck("positive witness13 phases",len(w)==13 and [v['phase']for v in w]==list(range(53,66)))
  for n,v in enumerate(w):
   t=v['phase'];key=(v['old_index'],*v['extra']);m=memos[t].get(key)
   ck("positive witness uses exact saved positive",m is not None and m[4]==1,[t,key])
   ck("positive witness exact inward carry",v['inward_after_third']==(None if t==65 else m[5]),[t,key])
   if t<65:
    rec=next(e for e in edges if e[0]==t and e[1]==levels[t].index(m)and e[2]==m[5])
    ck("positive witness same target",rec[5]==[w[n+1]['old_index'],*w[n+1]['extra']],[t,key])
 ck("single live exact root",[r['root']for r in result['roots']if r['feasible']]==[[105,11,16,8]])
 last=result['roots'][next(i for i,r in enumerate(result['roots'])if r['feasible'])]['witness'][-1]
 ck("single final full prefix",stages[65]['states'][last['old_index']]+last['extra']==[5,18,9,7])
 ck("execution root projection",[{'root':r['root'],'feasible':r['feasible'],'witness_steps':len(r['witness']or[])}for r in result['roots']]==execution['roots'])
 ck("stdout root projection",[{'root':r['root'],'feasible':r['feasible']}for r in result['roots']]==stdout['root_classifications'])
 for name,val in [('RECORDED_EDGES.json',{'columns':['phase','source_record','eta','base_carry','base_target_index','target_key','full_target','physical_ok','head_ok'],'records':edges}),('STATE_LINEAGE.json',{'columns':['phase','source_record','base_index','x','y','z','live','chosen_eta','full_prefix'],'records':lineage})]:
  (ROOT/name).write_text(json.dumps(val,separators=(',',':'))+'\n')
 report={'schema':'p196-terminal65-independent-saved-data-review-v1','status':'PASS','source':pin(Path(__file__).read_bytes()),'boundary':pin((ROOT/'DATA_REVIEW_BOUNDARY.json').read_bytes()),'original_index':pin((ROOT/'ORIGINAL_CUSTODY_INDEX.json').read_bytes()),'original_result':pin((ORIGINAL/'RESULT_DATA.json').read_bytes()),'checks':dict(checks),'check_count':sum(checks.values()),'counts':result['counts'],'physical_prefix_counts':[{'phase':t,'recorded':len(levels[t]),'unique':sum(k[0]==t for k in physical),'negative':sum(r[4]==0 for r in levels[t])}for t in levels],'components':{n:pin((ROOT/n).read_bytes())for n in ['RECORDED_EDGES.json','STATE_LINEAGE.json']},'sole_live_root':[105,11,16,8],'sole_final_prefix':[5,18,9,7],'query_invocations':0,'recursive_search_calls':0,'new_classifications':0,'Lean_invocations':0,'elapsed_seconds':time.monotonic()-start,'qualification':'Each recorded edge alternative is checked against exact immediate arithmetic and stored target classification. No recurrence, search, original query, witness extension or cap decision is executed.'}
 (ROOT/'DATA_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps({'status':'PASS','checks':report['check_count'],'counts':report['counts'],'components':report['components'],'elapsed_seconds':report['elapsed_seconds']}))
if __name__=='__main__':main()
