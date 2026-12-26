#!/usr/bin/env python3
"""Saved-list/mask/link provenance only. No recurrence, feasibility, extraction, generator or Lean execution."""
import json,pathlib,hashlib,collections
R=pathlib.Path('/workspace/scratch/494839441414/semantic_sparse_four_finite_review')
A=pathlib.Path('/workspace/scratch/494839441414/frontier_third_negative_certificate')
counts=collections.Counter();reads=[];node_records=[];link_records=[];seed_records=[]
def ck(cat,loc,ok):
 counts[cat]+=1
 if not ok:raise AssertionError(cat+':'+str(loc))
def pin(x):
 if isinstance(x,str):x=x.encode()
 return {'git_blob':hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest(),'bytes':len(x),'sha256':hashlib.sha256(x).hexdigest()}
def loadpin(p,expected=None):
 b=p.read_bytes();q=pin(b)
 if expected:ck('whole_input_bytes',p,q==expected)
 reads.append({'path':str(p),'pin':q});return json.loads(b)
def dump(n,v):
 b=(json.dumps(v,ensure_ascii=False,separators=(',',':'))+'\n').encode();(R/n).write_bytes(b);return pin(b)
idx=loadpin(A/'generated/SOURCE_INDEX.json')
bindings=loadpin(A/'EXTRACTION_BINDINGS.json')
I={}
for r in bindings['inputs']:
 v=loadpin(pathlib.Path(r['path']),r['pin']);I[r['name']]=v[r['field']] if r['field'] else v
data=loadpin(A/'extraction_attempt01/RESULT_DATA.json',idx['data'])
st={s['phase']:s for s in I['flat'] if 22<=s['phase']<=53}
ck('saved_phases',0,set(st)==set(range(22,54)))
edge_maps={}
for t,s in st.items():
 depth=17-(t-1)//4
 ck('saved_depth_and_bounds',t,all(len(q)==depth and all(type(x)==int and 0<=x<=18 for x in q) for q in s['states']))
 if t==22:continue
 em={}
 for ei,e in enumerate(s['edges']):
  i,c,j=e;ck('saved_edge_bounds',(t,ei),0<=i<len(st[t-1]['states']) and c in [0,1] and 0<=j<len(s['states']))
  ck('saved_edge_determinism',(t,ei),(i,c) not in em);em[i,c]=(j,ei)
 edge_maps[t-1]=em
one={}
for b,d in zip(I['oneBase']['levels'],I['oneDelta']['memo_extension']):
 t=b['phase'];ck('one_phase_pair',t,t==d['phase'])
 v=[];p=[]
 for i,(bv,bp,dv,dp) in enumerate(zip(b['visited'],b['live'],d['visited_added'],d['live_added'])):
  ck('one_disjoint_saved_masks',(t,i),(bv&dv)==0 and (bp&bv)==bp and (dp&dv)==dp)
  v.append(bv|dv);p.append(bp|dp)
 ck('one_saved_shape',t,len(v)==len(st[t]['states']))
 one[t]={'v':v,'live':p,'base':b['visited'],'initial':b['prior_dead']}
def one_origin(t,i,x):
 m=one[t];bit=1<<x
 if not (m['v'][i]&bit) or m['live'][i]&bit:return None
 return 'one_base' if m['base'][i]&bit else 'one_delta'
def merged(batches,n):
 out={}
 for origin,ls in batches:
  for l in ls:
   t=l['phase'];seen=set()
   for e in l['entries']:
    ck('memo_record_shape',(origin,t),len(e)==n+3)
    key=(t,*e[:n]);v,p,w=e[n:];ck('memo_mask_bounds',key,0<=v<1<<19 and (p&v)==p and (w&p)==w)
    ck('memo_unique_batch',key,key not in seen);seen.add(key)
    old=out.setdefault(key,{'v':0,'live':0,'origins':{}})
    ck('memo_disjoint_extensions',key,(old['v']&v)==0)
    old['v']|=v;old['live']|=p;old['origins'][origin]=v
 return out
two=merged([('two_base',I['twoBase']['levels']),('two_delta',I['twoDelta']['memo_extension'])],2)
three=merged([('third_base',I['thirdBase']['levels']),('third_sparse',I['sparse']['memo_extension'])],3)
def origin(layer,t,i,extras):
 if layer==1:return one_origin(t,i,extras[0])
 m=(two if layer==2 else three).get((t,i,*extras[:-1]))
 bit=1<<extras[-1]
 if not m or not(m['v']&bit) or m['live']&bit:return None
 return next(k for k,v in m['origins'].items() if v&bit)
ck('inherited_decision_totals',0,sum(v.bit_count() for l in one.values() for v in l['v'])==124289 and sum(l['v'].bit_count() for l in two.values())==38020 and sum(l['v'].bit_count() for l in three.values())==75390)
prior1={};prior2={};pc=collections.Counter()
def prior_add(layer,t,i,extras,label,row=None):
 key=(t,i,*extras);dst=prior1 if layer==1 else prior2
 ck('prior_original_unique',key,key not in dst);ck('prior_original_negative',key,origin(layer,t,i,extras) is not None)
 if row is not None:ck('prior_original_full_row',key,row==st[t]['states'][i]+extras)
 dst[key]=label;pc[label]+=1
for t,m in one.items():
 for i,bits in enumerate(m['initial']):
  for x in range(19):
   if bits&(1<<x):prior_add(1,t,i,[x],'initial')
for pack,label in [(I['priorMid'],'mid'),(I['priorLast'],'last')]:
 for l in pack['levels']:
  for n in l['nodes']:prior_add(1,l['phase'],n['old_index'],[n['extra']],label,n['row'])
for l in I['priorMixed']['one_levels']:
 for n in l['nodes']:prior_add(1,l['phase'],n['old_index'],[n['extra']],'mixed_one',n['row'])
for l in I['priorMixed']['two_levels']:
 for n in l['nodes']:prior_add(2,l['phase'],n['old_index'],[n['first_extra'],n['second_extra']],'mixed_two',n['row'])
ck('complete_prior_pool',0,dict(pc)=={'initial':8898,'mid':15848,'last':1302,'mixed_one':12536,'mixed_two':842} and dict(pc)==data['prior_counts'])
levels={li:{l['phase']:l for l in data[kind+'_levels']} for li,kind in [(1,'one'),(2,'two'),(3,'three')]}
node_index={};all_node_keys=set()
for layer,ls in levels.items():
 ck('full_layer_phases',layer,set(ls)==set(range(22,54)))
 for t,l in ls.items():
  seen=set()
  for ni,n in enumerate(l['nodes']):
   i,extras=n['old_index'],n['extras'];key=(t,i,*extras);ref=(layer,t,ni)
   ck('new_node_arity_bounds',ref,len(extras)==layer and all(type(x)==int and 0<=x<=18 for x in extras) and 0<=i<len(st[t]['states']))
   ck('new_node_full_row',ref,n['row']==st[t]['states'][i]+extras)
   ck('new_node_unique',ref,key not in seen);seen.add(key)
   o=origin(layer,t,i,extras);ck('new_node_exact_negative_origin',ref,o is not None and o==n['negative_origin'])
   if layer==1:ck('new_node_outside_prior1',ref,key not in prior1)
   if layer==2:ck('new_node_outside_prior2',ref,key not in prior2)
   if layer>1:ck('lower_one_not_already_negative',ref,one_origin(t,i,extras[0]) is None)
   if layer>2:ck('lower_two_not_already_negative',ref,origin(2,t,i,extras[:2]) is None)
   node_index[ref]=n;all_node_keys.add(ref);node_records.append([layer,t,ni,i,extras,o,pin(json.dumps(n['row'],separators=(',',':')))])
  ck('both_carries_per_node_count',(layer,t),len(l['branches'])==2*len(l['nodes']))
  if t==53:ck('no_new_terminal_node',layer,len(l['nodes'])==0)
used1={};used2={};graph=collections.defaultdict(list)
def resolve(ref,where,maxlayer,t,i,extras):
 kind,num=ref['kind'].split('_');layer=int(num)
 ck('reference_layer',where,1<=layer<=maxlayer and ref['phase']==t)
 if kind=='new':
  rid=(layer,t,ref['node']);ck('reference_new_exists',where,rid in node_index);n=node_index[rid]
  ck('reference_new_exact_prefix',where,n['old_index']==i and n['extras']==extras[:layer] and n['row']==st[t]['states'][i]+extras[:layer])
  return rid
 ck('reference_kind',where,kind=='prior' and layer<=2)
 key=(t,ref['old_index'],*ref['extras']);pm=prior1 if layer==1 else prior2
 ck('reference_prior_exists',where,key in pm)
 ck('reference_prior_exact_prefix',where,ref['old_index']==i and ref['extras']==extras[:layer])
 (used1 if layer==1 else used2)[key]=pm[key]
 return None
present=absent=0
for layer,ls in levels.items():
 for t,l in ls.items():
  seen=set()
  for bi,b in enumerate(l['branches']):
   ref=(layer,t,b['source']);eta=b['eta'];where=(layer,t,bi)
   ck('branch_source_and_bit',where,ref in node_index and eta in [0,1] and (b['source'],eta) not in seen);seen.add((b['source'],eta))
   n=node_index[ref];i=n['old_index']
   ck('saved_carry_vector_shape',where,len(b['high_carries'])==layer+1 and len(b['low_carries'])==layer+1 and all(c in [0,1] for c in b['high_carries']+b['low_carries']))
   ck('saved_inlet_endpoints',where,b['high_carries'][0]==b['old_carry'] and b['high_carries'][-1]==eta)
   ck('saved_extra_output_shape',where,len(b['next_extras'])==layer and all(type(x)==int and 0<=x<=18 for x in b['next_extras']))
   edge=edge_maps[t].get((i,b['old_carry']))
   if b['status']=='SAVED_BASE_EDGE_ABSENT_FINITE_REJECTION_REQUIRED':
    absent+=1;ck('exact_absent_saved_edge',where,edge is None)
    ck('absence_is_only_an_obligation',where,b['obligation']=='Generated partialEdgeB-plus-guard implication must reject this carry; saved graph absence is not a premise.' and 'target' not in b)
    target=None
   else:
    present+=1;ck('present_branch_status',where,b['status']=='SAVED_EDGE_TO_SAVED_NEGATIVE')
    ck('exact_saved_edge_join',where,edge==(b['target_old_index'],b['saved_edge_index']))
    e=st[t+1]['edges'][b['saved_edge_index']]
    ck('complete_original_saved_edge',where,e==[i,b['old_carry'],b['target_old_index']])
    target=resolve(b['target'],where,layer,t+1,b['target_old_index'],b['next_extras'])
    if target:graph[ref].append(target)
   link_records.append([layer,t,bi,b['source'],eta,b['old_carry'],b['high_carries'],b['low_carries'],b['next_extras'],b.get('saved_edge_index'),b.get('target_old_index'),b.get('target'),b['status']])
  ck('both_actual_Fin2_slots_retained',(layer,t),seen=={(n,e) for n in range(len(l['nodes'])) for e in [0,1]})
expected=[
 ([6,0,0,1],134,[18,11,6,13,16,15,9,7,5,13,0,1]),
 ([6,0,0,10],143,[18,11,6,13,16,15,9,7,5,13,0,10]),
 ([6,0,5,4],156,[18,11,6,13,16,15,9,7,5,13,5,4]),
 ([14,1,0,0],931,[18,11,6,13,16,15,9,7,6,10,0,0])]
roots=set();seed_count=0
for si,(s,(param,i,row)) in enumerate(zip(data['seeds'],expected)):
 r=I['sparse']['roots'][si]
 ck('seed_parameter_index_row',si,s['parameter']==param and s['old_index']==i and s['row']==row and st[22]['states'][i]==row and r['parameter']==param and r['old_index']==i and r['seed']==row)
 ck('only_C_has_restriction',si,s['first_extra_restriction']==('nonzero' if si==2 else 'none'))
 masks={(m[0],m[1]):m for m in r['masks']}
 ck('full361_saved_mask_groups',si,len(masks)==361)
 expected_extras=[[x,y,z] for x in range(19) for y in range(19) for z in range(19) if si!=2 or x!=0]
 ck('complete_seed_list_with_only361_omitted',si,[c['extras'] for c in s['initial']]==expected_extras)
 for ci,c in enumerate(s['initial']):
  x,y,z=c['extras'];m=masks[x,y];bit=1<<z;where=(si,ci)
  ck('seed_is_saved_completed_negative',where,bool((m[2]|m[3])&bit) and not(m[4]&bit) and not(m[5]&bit))
  rr=resolve(c['target'],where,3,22,i,c['extras'])
  if rr:roots.add(rr)
  seed_count+=1;seed_records.append([si,x,y,z,c['target']])
ck('27075_exact_admissible_seeds',0,seed_count==27075)
for entries,used,label in [(data['used_prior_one'],used1,'one'),(data['used_prior_two'],used2,'two')]:
 stated={(r['phase'],r['old_index'],*r['extras']):r['origin'] for r in entries}
 ck('exact_used_prior_references',label,len(stated)==len(entries) and stated==used)
# This is only reachability in the recorded finite link table, never a transition or feasibility search.
reachable=set(roots);todo=list(roots)
while todo:
 p=todo.pop()
 for q in graph[p]:
  if q not in reachable:reachable.add(q);todo.append(q)
ck('all_retained_new_nodes_reachable_from_exact_seed_table',0,reachable==all_node_keys)
actual_counts={'new_one_states':sum(len(l['nodes']) for l in levels[1].values()),'new_two_states':sum(len(l['nodes']) for l in levels[2].values()),'new_three_states':sum(len(l['nodes']) for l in levels[3].values()),'reconstructed_carries':len(link_records),'present_saved_edges':present,'absent_edge_obligations':absent,'initial_triples':seed_count,'omitted_C_first_zero':361}
ck('all_recorded_count_fields',0,actual_counts==data['counts'])
ck('original133_C_positive_preserved',0,I['sparse']['roots'][2]['survivors']==133 if 'survivors' in I['sparse']['roots'][2] else sum(m[4].bit_count() for m in I['sparse']['roots'][2]['masks'])==133)
ck('no_new_terminal_rows',0,all(not levels[l][53]['nodes'] for l in [1,2,3]))
ck('no_forced_history_qualification_changed',0,data['forced_history_reads']==0 and data['new_feasibility_queries']==0 and data['original_query_replays']==0 and data['transition_model_invocations']==0 and data['Lean_invocations']==0)
for r in reads:ck('unchanged_after_complete_read',r['path'],pin(pathlib.Path(r['path']).read_bytes())==r['pin'])
components=[]
for stem,rs,step in [('NODES',node_records,4000),('LINKS',link_records,4000),('SEEDS',seed_records,4000)]:
 for j in range(0,len(rs),step):
  n=f'{stem}_{j//step:02d}.json';components.append({'path':n,'pin':dump(n,{'schema':'p196-sparse-four-complete-'+stem.lower()+'-lineage-comparison-v1','first_record':j,'records':rs[j:j+step]})})
summary={'schema':'p196-sparse-four-complete-saved-lineage-review-v1','status':'PASS_EXACT_SAVED_NEGATIVE_PROVENANCE_AND_LINKS','checks':sum(counts.values()),'check_categories':dict(counts),'input_reads':reads,'counts':actual_counts,'used_prior_one':len(used1),'used_prior_two':len(used2),'components':components,'qualification':'All arithmetic carries and output extras are retained recorded values. They were not reevaluated. Every recorded saved-edge join, negative classification, source/target prefix, selected seed, prior-forest reference and recorded graph reachability is checked. The1590 absent saved edges remain explicit finite rejection obligations; no absence is an actual premise. All finite Lean certificates remain NOT_INVOKED.','executions':{'recurrence':0,'query':0,'feasibility':0,'generator':0,'extractor':0,'Lean':0,'native':0,'original_acquisition':0}}
p=dump('SAVED_LINEAGE_COMPARISON.json',summary);print(json.dumps({'status':summary['status'],'checks':summary['checks'],'counts':actual_counts,'pin':p,'components':components}))
