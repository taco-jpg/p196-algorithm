"""Static source, declaration, and saved-lineage checks. No recurrence or proof execution."""
from pathlib import Path
import json,re,hashlib
ROOT=Path('/dev/shm/semantic_preimage171_earlier_closure')
OUT=ROOT/'generated'
SRC=OUT/'source/P196/W20ScalarT240'
OLDROOT=Path('/workspace/scratch/494839441414/frontier_third_negative_certificate/generated')
PREP=Path('/workspace/scratch/494839441414/frontier_third_column_preparation/inputs')
P='Terminal22Preimage171Earlier'
MOD='P196.W20ScalarT240.'
NS='W20ScalarT240.'+P
checks=[]
def ck(name,ok,details=None):
 r={'name':name,'pass':bool(ok)}
 if details is not None:r['details']=details
 checks.append(r)
 if not ok:raise AssertionError(name)
def pin(t):
 b=t.encode() if isinstance(t,str) else t
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read_json(p):return json.loads(p.read_text())
def declarations(text,module,path):
 starts=list(re.finditer(r'^(?:(private) )?(theorem|lemma|def|abbrev|structure|inductive) ([A-Za-z0-9_]+)\b',text,re.M))
 namespace=re.search(r'^namespace (\S+)',text,re.M).group(1);out=[]
 source=pin(text)
 for j,m in enumerate(starts):
  tail=text[m.start():starts[j+1].start() if j+1<len(starts) else len(text)]
  stop=re.search(r'^(?:/--|/-!|#print axioms |end )',tail,re.M)
  if stop:tail=tail[:stop.start()]
  full=tail.rstrip()+'\n';kind=m.group(2);name=m.group(3)
  if kind in ['def','abbrev'] and '\n  |' in full:k=full.index('\n  |');separator='\n'
  elif kind in ['structure','inductive']:k=full.index(' where');separator=' where'
  elif kind in ['theorem','lemma'] and ':= by\n' in full:k=full.index(':= by\n');separator=':='
  else:k=full.index(':=');separator=':='
  typ=full[:k];body=full[k+len(separator):]
  ck('declaration.reconstruction.'+module+'.'+name,typ+separator+body==full)
  ck('declaration.interval.'+module+'.'+name,text[m.start():m.start()+len(full)]==full)
  out.append({'name':name,'kind':kind,'private':bool(m.group(1)),'module':module,'namespace':namespace,
   'qualified_name':namespace+'.'+name,'source':source,'source_file':path,
   'start_byte':len(text[:m.start()].encode()),'end_byte':len(text[:m.start()+len(full)].encode()),
   'full':full,'type':typ,'separator':separator,'body':body,'full_pin':pin(full),'type_pin':pin(typ),'body_pin':pin(body)})
 return out
idx=read_json(OUT/'SOURCE_INDEX.json')
ck('finite.source_count',len(idx['records'])==73)
records=[];own=[];texts={};by_decl={}
for r in idx['records']:
 t=(OUT/r['path']).read_text();ck('source.pin.'+r['module'],pin(t)==r['pin'])
 texts[r['module']]=t;records.append(r)
for suffix,expected in [('Support','bbac07a1ef3ed6069e3548a66a9d82f0e159b1a3'),('Actual','f41c9222b6f281a96d37b9536bfa65d8a39bece3')]:
 path=SRC/(P+suffix+'.lean.txt')
 if suffix=='Support':path.write_bytes((ROOT/(P+suffix+'.lean.txt')).read_bytes())
 t=path.read_text();ck('source.pin.'+suffix,pin(t)['git_blob']==expected)
 names=re.findall(r'^#print axioms (\S+)$',t,re.M)
 r={'module':MOD+P+suffix,'path':'source/P196/W20ScalarT240/'+path.name,'pin':pin(t),
    'imports':re.findall(r'^import (\S+)$',t,re.M),'printed_declarations':[NS+'.'+n for n in names],
    'source_prints':names,'status':'SOURCE_ONLY_NOT_INVOKED'}
 records.append(r);texts[r['module']]=t
for r in records:
 t=texts[r['module']]
 ck('source.no_escape.'+r['module'],not re.search(r'\b(sorry|admit|native_decide|unsafe|axiom)\b',t))
 ds=declarations(t,r['module'],r['path']);own+=ds
 for d in ds:
  ck('declaration.unique.'+d['qualified_name'],d['qualified_name'] not in by_decl)
  by_decl[d['qualified_name']]=d
 ck('source.prints.'+r['module'],re.findall(r'^#print axioms (\S+)$',t,re.M)==r['source_prints'])
 ck('source.print_targets.'+r['module'],all(n in {d['name'] for d in ds} for n in r['source_prints']))

d=read_json(ROOT/'extraction_attempt01/RESULT_DATA.json')
flat=read_json(PREP/'flat.json')['source_stages'];stages={x['phase']:x for x in flat}
onebase=read_json(PREP/'one_base.json');onedelta=read_json(PREP/'one_delta.json')
twobase=read_json(PREP/'two_base.json');twodelta=read_json(PREP/'two_delta.json')
mb={x['phase']:x for x in onebase['levels']};md={x['phase']:x for x in onedelta['memo_extension']}
tb={x['phase']:{(e[0],e[1]):e for e in x['entries']} for x in twobase['levels']}
td={x['phase']:{(e[0],e[1]):e for e in x['entries']} for x in twodelta['memo_extension']}
of=dict(onedelta['forced_memo']);tf={x['phase']:dict(x['entries']) for x in twobase['forced_levels']}
levels={'new_1':{l['phase']:l for l in d['one_levels']},'new_2':{l['phase']:l for l in d['two_levels']},
 'forced_1':{l['phase']:l for l in d['forced_one_levels']},'forced_2':{l['phase']:l for l in d['forced_two_levels']}}
def tree_members_literal(name,suffix):
 ds=by_decl[NS+'.'+name];tokens=re.findall(r'\.node|\.empty|\[|]|,|\(|\)|[0-9]+',ds['body'])
 at=0
 def parse():
  nonlocal at
  if tokens[at]=='.empty':at+=1;return []
  ck('tree.node_form.'+name,tokens[at:at+2]==['(','.node']);at+=2
  a=parse();ck('tree.row_open.'+name,tokens[at]=='[');at+=1;q=[]
  while tokens[at]!=']':
   if tokens[at]!=',':q.append(int(tokens[at]))
   at+=1
  at+=1;b=parse();ck('tree.node_close.'+name,tokens[at]==')');at+=1
  return a+[q]+b
 qs=parse();ck('tree.tokens_complete.'+name,at==len(tokens));return qs
for kind,ls in levels.items():
 layer=int(kind[-1]);forced=kind.startswith('forced')
 for s,l in ls.items():
  for i,n in enumerate(l['nodes']):
   pre=kind+'.'+str(s)+'.'+str(i)
   ck('lineage.row.'+pre,n['row']==stages[s]['states'][n['old_index']]+n['extras'])
   ck('lineage.extra_count.'+pre,len(n['extras'])==layer)
   if forced:
    ck('lineage.required_carry.'+pre,n['required_carry']==n['remaining_code']%2)
    if layer==1:ck('lineage.recorded_negative.'+pre,n['original_negative_key'] in of and of[n['original_negative_key']] is None)
    else:ck('lineage.recorded_negative.'+pre,n['original_negative_key'] in tf[s] and tf[s][n['original_negative_key']]==0)
   elif layer==1:
    bit=1<<n['extras'][0];i0=n['old_index'];o=n['negative_origin']
    visited=mb[s]['visited'][i0] if o=='one_base' else md[s]['visited_added'][i0]
    live=mb[s]['live'][i0] if o=='one_base' else md[s]['live_added'][i0]
    ck('lineage.recorded_negative.'+pre,bool(visited&bit) and not bool(live&bit))
   else:
    origin=n['negative_origin'];e=(tb if origin=='two_base' else td)[s][(n['old_index'],n['extras'][0])];bit=1<<n['extras'][1]
    ck('lineage.recorded_negative.'+pre,bool(e[2]&bit) and not bool(e[3]&bit))
  ck('lineage.two_bits.'+kind+'.'+str(s),sorted((b['source'],b['eta']) for b in l['branches'])==[(i,e) for i in range(len(l['nodes'])) for e in [0,1]])
  for bi,b in enumerate(l['branches']):
   n=l['nodes'][b['source']];pre=kind+'.'+str(s)+'.branch'+str(bi)
   if b['status']=='FORCED_CARRY_GATE_REJECTION':
    ck('lineage.gate_rejection.'+pre,b['old_carry']!=n['required_carry'])
   elif b['status']=='SAVED_BASE_EDGE_ABSENT_FINITE_REJECTION_REQUIRED':
    ck('lineage.recorded_absence.'+pre,not any(e[:2]==[n['old_index'],b['old_carry']] for e in stages[s+1]['edges']))
   else:
    e=stages[s+1]['edges'][b['saved_edge_index']]
    ck('lineage.edge_join.'+pre,e==[n['old_index'],b['old_carry'],b['target_old_index']])
    target=b['target'];lt=int(target['kind'][-1])
    if target['kind'] in levels:
     dst=levels[target['kind']][s+1]['nodes'][target['node']]
     ck('lineage.target_index.'+pre,target['phase']==s+1 and dst['old_index']==b['target_old_index'])
     ck('lineage.target_extra_projection.'+pre,dst['extras']==b['next_extras'][:lt])
     if target['kind'].startswith('forced'):
      ck('lineage.remaining_code.'+pre,dst['remaining_code']==n['remaining_code']//2)
    else:
     ck('lineage.prior_target.'+pre,target['phase']==s+1 and target['old_index']==b['target_old_index'] and target['extras']==b['next_extras'][:lt])
  if forced:
   for code in sorted({n['remaining_code'] for n in l['nodes']}):
    nm=('fOne' if layer==1 else 'fTwo')+str(s)+'_'+str(code)+'Tree'
    expected=sorted(n['row'] for n in l['nodes'] if n['remaining_code']==code)
    ck('source.saved_tree.'+nm,tree_members_literal(nm,'')==expected)
  else:
   nm=('a' if layer==1 else 'b')+'Tree'+str(s)
   ck('source.saved_tree.'+nm,tree_members_literal(nm,'')==sorted(n['row'] for n in l['nodes']))

parts=read_json(OUT/'PARTITIONS.json')['records']
ck('partitions.count',len(parts)==100)
for p in parts:
 name=p['theorem'];m=re.search(r'^(.*)Part([0-9]+)_([0-9]+)$',name)
 rowsname=m.group(1)+'Rows'+m.group(2)+'_'+m.group(3)
 rowdef=by_decl[NS+'.'+rowsname]
 qs=json.loads(rowdef['body'].strip())
 ck('partition.rows.'+name,qs==p['rows'] and len(qs)<=32)
 proof=by_decl[NS+'.'+name]
 ck('partition.whole_claim.'+name,p['claim'] in proof['type'] and proof['body'].strip()=='by\n  decide +kernel')
 ck('partition.no_gate_dropped.'+name,('forced' not in p['claim'] or 'forcedOneStepClaim' in p['claim'] or 'forcedTwoStepClaim' in p['claim']))
ck('finite.empty_one_53',by_decl[NS+'.empty_one_53']['body'].strip()=='by\n  rfl')
ck('finite.empty_two_53',by_decl[NS+'.empty_two_53']['body'].strip()=='by\n  rfl')
ck('finite.all_seed_source_coefficients',all(NS+'.pairCoverSource'+str(i).zfill(2) in by_decl for i in range(19)))
for i in range(19):
 typ=by_decl[NS+'.pairCoverSource'+str(i).zfill(2)]['type']
 ck('finite.seed_all_next_and_inlet.'+str(i),'∀ v : Fin 19, ∀ eta : Fin 2' in typ)
 ck('finite.seed_linked_actual_carry.'+str(i),'('+str(i)+'+(v.val+eta.val)/10)/10=0 →' in typ)
ck('actual.source_same_context','(hcase : CaseFacts rows b (0 : Fin 4))' in texts[MOD+P+'Actual'])
ck('actual.final_claim','highCarry (b+23) (rows.getD (b+23) []) 12 ≠\n      highCarry (b+24) (rows.getD (b+24) []) 12' in texts[MOD+P+'Actual'])
ck('actual.all_suffix_steps',all('oneStep'+str(s) in texts[MOD+P+'Actual'] and 'twoStep'+str(s) in texts[MOD+P+'Actual'] for s in range(25,53)))
ck('actual.no_saved_ordinal_premise',not re.search(r'\((?:future|ordinal|saved)_',texts[MOD+P+'Actual']))

oldidx=read_json(OLDROOT/'SOURCE_INDEX.json');oldmap={r['module']:r for r in oldidx['files']}
oldcalled=[];oldrefs=[]
names=['Guards']+['Tree'+str(s) for s in range(22,54)]+['Step'+str(s) for s in range(22,53)]
for suffix in names:
 module=MOD+'Terminal22PersistentThreeColumnFourCut'+suffix
 r=oldmap[module];path=OLDROOT/r['path'];text=path.read_text()
 ck('prior.full_source_pin.'+module,pin(text)==r['pin'])
 ds=declarations(text,module,'reference/old_finite/'+path.name)
 chosen=[x for x in ds if re.fullmatch(r'(one|two)(Tree|At|Step)[0-9]+|oneGuard',x['name'])]
 oldcalled+=chosen
 oldrefs.append({'module':module,'path':'reference/old_finite/'+path.name,'pin':pin(text),'imports':r['imports'],
  'qualification':'Exact retained source from closed185 packet; native acceptance is not inferred.'})
ownwhole={'schema':'p196-preimage171-complete-own-declarations-v1','namespace':NS,'records':own}
whole=json.dumps(ownwhole,indent=2)+'\n'
(OUT/'DECLARATIONS.json').write_text(whole)
chunks=[]
for a in range(0,len(own),80):
 obj={'schema':'p196-complete-declaration-part-v1','whole':pin(whole),'start':a,'end':min(a+80,len(own)),'records':own[a:a+80]}
 path='declarations/PART_'+str(a//80).zfill(3)+'.json';text=json.dumps(obj,indent=2)+'\n'
 (OUT/path).parent.mkdir(parents=True,exist_ok=True);(OUT/path).write_text(text);chunks.append({'path':path,**pin(text),'start':a,'end':min(a+80,len(own))})
(OUT/'DECLARATION_INDEX.json').write_text(json.dumps({'schema':'p196-complete-declaration-parts-index-v1','whole':pin(whole),'records':len(own),'parts':chunks},indent=2)+'\n')
(OUT/'OLD_FINITE_CALLED_API.json').write_text(json.dumps({'schema':'p196-preimage171-exact-old-finite-api-v1','source_index':pin((OLDROOT/'SOURCE_INDEX.json').read_bytes()),'sources':oldrefs,'records':oldcalled},indent=2)+'\n')
newmap={r['module']:r for r in records};seen=set();active=set();order=[]
def visit(m):
 if m in seen:return
 ck('imports.acyclic.'+m,m not in active);active.add(m)
 for dep in newmap[m]['imports']:
  if dep in newmap:visit(dep)
 active.remove(m);seen.add(m);order.append(m)
for m in newmap:visit(m)
fullindex={'schema':'p196-preimage171-earlier-complete75-source-index-v1','status':'SOURCE_ONLY_NOT_INVOKED',
 'namespace':NS,'records':records,'build_order':order,'counts':{'sources':75,'prints':sum(len(r['printed_declarations']) for r in records),'own_declarations':len(own),'closed_parts':len(parts)},
 'data':pin((ROOT/'extraction_attempt01/RESULT_DATA.json').read_bytes()),'finite73_source_index':pin((OUT/'SOURCE_INDEX.json').read_bytes()),
 'native_invocations':0,'new_queries':0}
(OUT/'COMPLETE_SOURCE_INDEX.json').write_text(json.dumps(fullindex,indent=2)+'\n')
comp={'schema':'p196-preimage171-earlier-author-static-comparison-v1','status':'PASS_STATIC_SOURCE_AND_SAVED_LINEAGE_ONLY',
 'checks':checks,'counts':{'checks':len(checks),'own_declarations':len(own),'old_called_declarations':len(oldcalled),'old_full_source_reads':len(oldrefs),
 'new_nodes':2559,'represented_bit_obligations':5118,'closed_parts':100},'source_index':pin((OUT/'COMPLETE_SOURCE_INDEX.json').read_bytes()),
 'qualification':'No arithmetic transition, recurrence, feasibility search, closed Lean certificate, or compiler was evaluated. Missing saved edges remain explicit finite implications.'}
(OUT/'AUTHOR_COMPARISON.json').write_text(json.dumps(comp,indent=2)+'\n')
print(json.dumps({'counts':comp['counts'],'source_index':pin((OUT/'COMPLETE_SOURCE_INDEX.json').read_bytes()),'declaration_index':pin((OUT/'DECLARATION_INDEX.json').read_bytes()),'comparison':pin((OUT/'AUTHOR_COMPARISON.json').read_bytes())},indent=2))

