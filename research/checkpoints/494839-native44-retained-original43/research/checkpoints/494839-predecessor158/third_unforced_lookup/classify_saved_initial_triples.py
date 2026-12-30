from pathlib import Path
import json,hashlib,time

ROOT=Path(__file__).resolve().parent
PREP=Path('/workspace/scratch/494839441414/frontier_third_column_preparation')
THIRD=Path('/workspace/scratch/494839441414/root_third_column_execution/RESULT_DATA.json')
PINS={'flat':'d28845cb5f2c91f06c0fdbfc08d9fdc8d7f2c5ee','one_base':'d5e9fa65544e5cf19fa7b282b784d9355fa9faff','one_delta':'a700b0bee8f6376202ec0bb2f8c1720c879b87ad','two_base':'35d8a3788fbd6594bf5ad5bd02ec34e0193b73f8','two_delta':'8606d092da1cdd20e510c5024faf03a69cb0787a','incoming':'7681c911865804e94d84947f7608d16b4f3e5937'}
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def load(path,expected):
 b=path.read_bytes();p=pin(b);assert p['git_blob']==expected
 return json.loads(b),{'path':str(path),'pin':p}
started=time.monotonic();v={};inputs={}
for k,g in PINS.items():v[k],inputs[k]=load(PREP/'inputs'/(k+'.json'),g)
third,inputs['third']=load(THIRD,'178c001ffe5daaee40e45d1480488d3a064fe692')
assert third['complete'] and third['counts']['new_exclusions']==4
one_level=next(r for r in v['one_base']['levels'] if r['phase']==22)
one_delta=next(r for r in v['one_delta']['memo_extension'] if r['phase']==22)
one=[(a|b,c|d) for a,b,c,d in zip(one_level['visited'],one_delta['visited_added'],one_level['live'],one_delta['live_added'])]
two={(i,x):(p,l,w) for r in v['two_base']['levels'] if r['phase']==22 for i,x,p,l,w in r['entries']}
for r in v['two_delta']['memo_extension']:
 if r['phase']==22:
  for i,x,p,l,w in r['entries']:
   a,b,c=two.get((i,x),(0,0,0));assert a&p==0;two[(i,x)]=(a|p,b|l,c|w)
three={(i,x,y):(p,l,w) for r in third['levels'] if r['phase']==22 for i,x,y,p,l,w in r['entries']}
two_forced=dict(next(r['entries'] for r in v['two_base']['forced_levels'] if r['phase']==22))
three_forced=dict(next(r['entries'] for r in third['forced_levels'] if r['phase']==22))
rows=next(r['states'] for r in v['flat']['source_stages'] if r['phase']==22)
contexts={r['id']:r for r in third['incoming_contexts']};allowed={r['preimage']:r for r in third['incoming_preimages']}
decisions={(r['preimage'],r['future']):r for r in third['future_decisions']}
def label(p):return (p['V'],p['K'],p['x'],p['y'])
MASK=(1<<19)-1;roots=[]
for root in third['new_excluded_parameters']:
 ids=[i for i,r in enumerate(rows) if r==root['row']];assert len(ids)==1;i=ids[0]
 result={'parameter':list(label(root)),'old_index':i,'seed':root['row'],'masks':[]}
 totals={'dead_from_one':0,'dead_from_two':0,'dead_from_three':0,'live_from_three':0,'unknown':0};unknown=set()
 for x in range(19):
  for y in range(19):
   masks=[0,0,0,0,0];ov,ol=one[i];tv,tl,tw=two.get((i,x),(0,0,0));uv,ul,uw=three.get((i,x,y),(0,0,0))
   for z in range(19):
    one_dead=bool(ov&(1<<x)) and not bool(ol&(1<<x));two_dead=bool(tv&(1<<y)) and not bool(tl&(1<<y));three_seen=bool(uv&(1<<z));three_live=bool(ul&(1<<z))
    assert not (three_live and (one_dead or two_dead))
    cat=0 if one_dead else 1 if two_dead else 2 if three_seen and not three_live else 3 if three_seen else 4
    masks[cat]|=1<<z
    if cat==4:unknown.add((x,y,z))
   assert sum(masks)==MASK
   for name,mask in zip(totals,masks):totals[name]+=mask.bit_count()
   result['masks'].append([x,y,*masks])
 assert sum(totals.values())==6859
 result['counts']={**totals,'known_dead':sum(totals[n] for n in ['dead_from_one','dead_from_two','dead_from_three']),'known_live':totals['live_from_three'],'total':6859}
 # Universal reuse of all eight saved carry codes is an inference from
 # recorded decisions, not a transition search. A positive shorter decision
 # is never lifted to a positive third-column decision.
 enhanced=[];still_unknown=set();forced_dead=0;forced_live=0
 for x,y,dm1,dm2,dm3,lm,um in result['masks']:
  dead=dm1|dm2|dm3;live=lm;unseen=0
  for z in range(19):
   if not um&(1<<z):continue
   statuses=[]
   for code in range(8):
    a=two_forced.get(((i*19+x)*19+y)*8+code)
    b=three_forced.get((((i*19+x)*19+y)*19+z)*8+code)
    assert not (a==0 and b in (1,2))
    statuses.append(1 if b in (1,2) else 0 if a==0 or b==0 else None)
   if 1 in statuses:live|=1<<z;forced_live+=1
   elif all(s==0 for s in statuses):dead|=1<<z;forced_dead+=1
   else:unseen|=1<<z;still_unknown.add((x,y,z))
  assert dead+live+unseen==MASK;enhanced.append([x,y,dead,live,unseen])
 result['all_saved_memos_masks']=enhanced
 result['all_saved_memos_counts']={'known_dead':sum(a[2].bit_count() for a in enhanced),'known_live':sum(a[3].bit_count() for a in enhanced),'unknown':len(still_unknown),'added_dead_by_all_eight_codes':forced_dead,'added_live_by_positive_third_forced':forced_live,'total':6859}
 original_records=[r for r in v['two_base']['records'] if label(v['incoming']['preimages'][r['preimage']])==label(root)]
 original_choices=sorted({(r['preimage'],wi) for r in original_records for wi in r['retained_future']})
 result['original_context_records']=original_records;result['conditional_choices']=[];image_unknown=set()
 for pi,wi in original_choices:
  p=v['incoming']['preimages'][pi];w=p['witnesses'][wi];a=allowed[pi];ctx=contexts[a['context']]
  assert a['complete'] and ctx['complete'] and a['old_index']==i and decisions[(pi,wi)]['feasible'] is False
  code=w['c22']+2*w['c23']+4*w['c24'];cs={'projected_dead':0,'forced_two_dead':0,'forced_three_dead':0,'forced_three_live':0,'unknown':0}
  for at in a['candidate_indices']:
   q=ctx['triples'][at];x,y,z=q['x22'],q['y22'],q['z22']
   if (x,y,z) in still_unknown:image_unknown.add((x,y,z))
   ov,ol=one[i];tv,tl,_=two.get((i,x),(0,0,0))
   if ov&(1<<x) and not ol&(1<<x) or tv&(1<<y) and not tl&(1<<y):cs['projected_dead']+=1;continue
   a2=two_forced.get(((i*19+x)*19+y)*8+code);a3=three_forced.get((((i*19+x)*19+y)*19+z)*8+code)
   if a2==0:cs['forced_two_dead']+=1
   elif a3==0:cs['forced_three_dead']+=1
   elif a3 in (1,2):cs['forced_three_live']+=1
   else:cs['unknown']+=1
  result['conditional_choices'].append({'preimage':pi,'future':wi,'context':a['context'],'c21':p['c21'],'low21':p['low21'],'carries':[w['c22'],w['c23'],w['c24']],'candidate_count':len(a['candidate_indices']),'counts':cs})
 result['conditional_summary']={'records':len(original_records),'choices':len(original_choices),'candidate_lookups':sum(x['candidate_count'] for x in result['conditional_choices']),'all_actual_saved_choices_closed':all(x['counts']['unknown']==0 and x['counts']['forced_three_live']==0 for x in result['conditional_choices']),'unforced_unknown_in_retained_incoming_image':len(image_unknown),'unforced_unknown_outside_all_retained_incoming_images':len(still_unknown-image_unknown)}
 if still_unknown:
  x,y,z=min(still_unknown);result['first_unclassified']={'triple':[x,y,z],'two_forced_codes':[two_forced.get(((i*19+x)*19+y)*8+c) for c in range(8)],'three_forced_codes':[three_forced.get((((i*19+x)*19+y)*19+z)*8+c) for c in range(8)],'claim':'An absent saved classification is unknown, not a surviving path or a counterexample.'}
 roots.append(result)
summary=[{'parameter':r['parameter'],'old_index':r['old_index'],'unforced_memo_only':r['counts'],'all_saved_memos':r['all_saved_memos_counts'],'conditional':r['conditional_summary']} for r in roots]
answer={'schema':'P196.third-column-four-roots-read-only-memo-classification.v1','status':'COMPLETE_LOOKUP_ONLY_NOT_A_NEW_FEASIBILITY_QUERY','inputs':inputs,'source_program':pin(Path(__file__).read_bytes()),'elapsed_seconds':time.monotonic()-started,'initial_triples_per_root':6859,'total_initial_triples':27436,'third_unforced_phase22_entries':len(three),'mask_columns':['first_extra','second_extra','dead_one_mask','dead_two_mask','dead_three_mask','live_three_mask','unknown_mask'],'all_saved_masks_columns':['first_extra','second_extra','dead_mask','live_mask','unknown_mask'],'roots':roots,'summary':summary,'all_four_unforced_families_closed':all(r['all_saved_memos_counts']['known_dead']==6859 for r in roots),'qualification':'Exact saved mask/key lookup, metadata joins and universal coverage of eight stored initial carry codes. Positive shorter projections do not prove a positive three-column state. Missing entries remain unknown. Conditional closures retain the original incoming preimage and c22/c23/c24; they are not unconditioned initial-family exclusions. No finite Lean certificate is claimed.','feasibility_queries':0,'transition_or_recurrence_evaluations':0,'old_query_replays':0,'Lean_invocations':0}
text=json.dumps(answer,indent=2)+'\n';path=ROOT/'RESULT_DATA.json';assert not path.exists();path.write_text(text)
receipt={'schema':'P196.third-column-read-only-classification-receipt.v1','program':answer['source_program'],'result':pin(text.encode()),'elapsed_seconds':answer['elapsed_seconds'],'operation':'One authorized saved-data classification invocation; no update/future/norm or mathematical feasibility call.','summary':summary,'input_count':len(inputs),'feasibility_queries':0,'Lean_invocations':0}
(ROOT/'EXECUTION.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
