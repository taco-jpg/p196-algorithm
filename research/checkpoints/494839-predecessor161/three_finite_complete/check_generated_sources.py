import json,pathlib,re,hashlib,collections
ROOT=pathlib.Path(__file__).resolve().parent
G=ROOT/'generated'
def pin(x):
 b=x.encode() if isinstance(x,str) else x
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_text())
counts=collections.Counter()
def ck(p,c):
 counts[c]+=1
 if not p:raise AssertionError(c)
d=read(ROOT/'extraction_attempt01/RESULT_DATA.json');idx=read(G/'SOURCE_INDEX.json');ds=read(G/'DECLARATIONS.json');ps=read(G/'PARTITIONS.json');api=read(G/'PUBLIC_API.json')
ns=idx['namespace'];old='Terminal22PersistentTwoColumnFourCut'
decl={r['declaration']['name']:r for r in ds['records']};sources={}
ck(len(decl)==1925,'unique declarations')
for f in idx['files']:
 t=(G/f['path']).read_text();sources[f['module']]=t
 ck(pin(t)==f['pin'],'source identity')
 ck(re.findall(r'^import (\S+)$',t,re.M)==f['imports'],'complete imports')
 ck([ns+'.'+n for n in re.findall(r'^#print axioms (\S+)$',t,re.M)]==f['axiom_names'],'complete qualified axiom commands')
 ck(not re.search(r'^\s*(axiom|sorry|admit|unsafe)\b|\bnative_decide\b|\bby_contra\b',t,re.M),'no proof escape or unsupported tactic')
 ck('  rw [' not in t,'rewrite-before-explicit-proof discipline')
 ck(f['prior_status']=='NOT_INVOKED','source status')
for r in ds['records']:
 a=r['declaration'];t=sources[r['module']];sp=a['source_span'];raw=t[sp['start']:sp['end']]
 ck(pin(raw)==sp['pin'] and raw.rstrip()==a['full'],'whole declaration byte span')
 ck(a['type']+a['separator']+a['body']==a['full'],'exact type body separator')
 for field in ['full','type','body']:ck(pin(a[field]+'\n')==a[field+'_pin'],'declaration '+field+' identity')
 ck(r['qualifiedName']==ns+'.'+a['name'],'declaration namespace')
for r in api['records']:ck(r==decl[r['declaration']['name']],'public API full declaration')
def body(n):return decl[n]['declaration']['body']
def dtype(n):return decl[n]['declaration']['type']
def tree_rows(text):
 toks=re.findall(r'\.node|\.empty|\(|\)|\[[0-9,]*\]',text)
 ck(''.join(toks)==re.sub(r'\s+','',text),'tree token coverage');at=0
 def walk():
  nonlocal at
  if toks[at]=='.empty':at+=1;return []
  ck(toks[at:at+2]==['(','.node'],'tree constructor');at+=2
  left=walk();q=json.loads(toks[at]);at+=1;right=walk();ck(toks[at]==')','tree closing delimiter');at+=1
  return left+[q]+right
 rows=walk();ck(at==len(toks),'complete tree parsing');return rows
levels={kind:{l['phase']:l for l in d[kind+'_levels']} for kind in ['one','two','three']}
for p in ps['phases']:
 s=p['phase']
 for kind,prefix in [('one','a'),('two','b'),('three','three')]:
  expected=sorted(n['row'] for n in levels[kind][s]['nodes'])
  ck(tree_rows(body(prefix+'Tree'+str(s)))==expected==p[kind+'_rows'],'full literal tree matches data')
  ck(len(expected)==len({tuple(q) for q in expected}),'unique tree rows')
 ck(body('oneTree'+str(s))=='.join '+old+'.oneTree'+str(s)+' (.leaf aTree'+str(s)+')','unchanged prior one forest reference')
 ck(body('twoTree'+str(s))=='.join (.leaf '+old+'.twoTree'+str(s)+') (.leaf bTree'+str(s)+')','unchanged prior two tree reference')
for p in ps['parts']:
 kind=p['kind'];s=p['phase'];n=p['source'];th=p['theorem'];klass={'one':'forestStepClaim','two':'projectedForestStepClaim','three':'tripleTreeStepClaim'}[kind]
 ck(json.loads(body(n))==p['rows'] and 1<=len(p['rows'])<=32,'closed part exact rows')
 target=' oneTree'+str(s+1)+(' twoTree'+str(s+1) if kind!='one' else '')+(' threeTree'+str(s+1) if kind=='three' else '')
 ck(dtype(th)=='theorem '+th+' :\n    '+klass+' '+str(s)+' '+n+target+' (oneGuard '+str(s+1)+')','closed full Fin2 implication interface')
 ck(body(th)=='by\n  unfold '+klass+'\n  decide +kernel','closed kernel proof body')
for p in ps['phases'][:-1]:
 s=p['phase']
 for kind in ['one','two','three']:
  pts=[q for q in ps['parts'] if q['kind']==kind and q['phase']==s]
  ck([r for q in pts for r in q['rows']]==p[kind+'_rows'],'complete phase partition coverage')
  gs=[g for g in ps['groups'] if g['kind']==kind and g['phase']==s]
  ck([q for g in gs for q in g['rows']]==p[kind+'_rows'],'complete group coverage')
  for g in gs:
   same=[q for q in pts if q['part'] in g['chunks']]
   ck(1<=len(same)<=8 and body(g['source'])==' ++ '.join(q['source'] for q in same),'exact group append')
 ck(body('oneStep'+str(s)).count(old+'.oneStep'+str(s))==1,'one prior certificate reused once')
 ck(body('twoStep'+str(s)).count(old+'.twoStep'+str(s))==1,'two prior certificate reused once')
 ck(all(n in body('twoStep'+str(s)) for n in ['from_projected_tree_step','extend_projected_forests','append_projected_sources']),'complete two forest lift APIs')
expected={(i,x) for i in range(4) for x in range(19) if not(i==2 and x==0)}
ck({(c['i'],c['x']) for c in ps['seed_cases']}==expected and len(ps['seed_cases'])==75,'only C first-zero seed case omitted')
for c in ps['seed_cases']:ck(body(c['theorem'])=='by\n  decide +kernel' and c['closed_cases']==361,'closed seed proof body')
ck('(hc : i.val=2 → x.val≠0)' in dtype('seed_triple_cover'),'exact public seed premise')
ck('exact False.elim ((hc rfl) rfl)' in body('seed_triple_cover') and body('seed_triple_cover').count('exact seedCase')==75,'complete seed case assembly')
for n in ['emptyOne53','emptyTwo53','emptyThree53']:ck(body(n)=='by\n  rfl','literal empty53 endpoint')
flat=read(pathlib.Path('/workspace/scratch/494839441414/frontier_third_column_preparation/inputs/flat.json'))['source_stages']
stages={s['phase']:s for s in flat if 22<=s['phase']<=53}
out={t:{(i,c):(j,ei) for ei,(i,c,j) in enumerate(stages[t+1]['edges'])} for t in range(22,53)}
prior1=set();prior2=set()
base=read(pathlib.Path('/workspace/scratch/494839441414/frontier_third_column_preparation/inputs/one_base.json'))
for l in base['levels']:
 for i,m in enumerate(l['prior_dead']):
  for x in range(19):
   if m&(1<<x):prior1.add((l['phase'],i,x))
for file in ['prior_mid.json','prior_last.json']:
 for l in read(ROOT/'inputs'/file)['levels']:
  for n in l['nodes']:prior1.add((l['phase'],n['old_index'],n['extra']))
mixed=read(ROOT/'inputs/prior_mixed.json')
for l in mixed['one_levels']:
 for n in l['nodes']:prior1.add((l['phase'],n['old_index'],n['extra']))
for l in mixed['two_levels']:
 for n in l['nodes']:prior2.add((l['phase'],n['old_index'],n['first_extra'],n['second_extra']))
ck(len(prior1)==38584 and len(prior2)==842,'complete old forest state sets')
def target_check(ref,t,i,extras):
 kind,layer=ref['kind'].split('_');layer=int(layer)
 ck(ref['phase']==t and 1<=layer<=len(extras),'same phase and shorter projection')
 if kind=='prior':
  ck(ref['old_index']==i and ref['extras']==extras[:layer],'exact old target coordinates')
  ck((t,i,*ref['extras']) in (prior1 if layer==1 else prior2),'old target present in reused certificate')
 else:
  ck(kind=='new','new target tag');n=levels[['one','two','three'][layer-1]][t]['nodes'][ref['node']]
  ck(n['old_index']==i and n['extras']==extras[:layer],'same-row new destination projection')
  ck(n['row']==stages[t]['states'][i]+extras[:layer],'actual destination row literal')
branches=absent=present=0
for layer,kind in enumerate(['one','two','three'],1):
 for s,l in levels[kind].items():
  seen=set()
  for n in l['nodes']:
   ck(len(n['extras'])==layer and n['row']==stages[s]['states'][n['old_index']]+n['extras'],'exact new source row and depth')
   ck(n['negative_origin'] in ['one_base','one_delta','two_base','two_delta','third_base','third_sparse'],'saved negative provenance retained')
  for b in l['branches']:
   key=(b['source'],b['eta']);ck(key not in seen and b['eta'] in [0,1],'unique actual Fin2 carry branch');seen.add(key)
   n=l['nodes'][b['source']];ck(len(b['next_extras'])==layer and len(b['high_carries'])==layer+1 and len(b['low_carries'])==layer+1,'complete linked-carry field arities')
   ck(b['high_carries'][0]==b['old_carry'] and b['high_carries'][-1]==b['eta'] and all(c in [0,1] for c in b['high_carries']+b['low_carries']),'retained carry-coordinate bounds')
   ck(all(0<=x<=18 for x in b['next_extras']),'retained output-coordinate bounds')
   e=out[s].get((n['old_index'],b['old_carry']));branches+=1
   if b['status']=='SAVED_BASE_EDGE_ABSENT_FINITE_REJECTION_REQUIRED':
    absent+=1;ck(e is None and 'not a premise' in b['obligation'],'absent edge stays a pending Lean obligation')
   else:
    present+=1;ck(b['status']=='SAVED_EDGE_TO_SAVED_NEGATIVE' and e==(b['target_old_index'],b['saved_edge_index']),'exact original saved edge index and target')
    target_check(b['target'],s+1,b['target_old_index'],b['next_extras'])
  ck(len(seen)==2*len(l['nodes']) and seen=={(i,c) for i in range(len(l['nodes'])) for c in [0,1]},'both carry obligations for every fresh row')
ck((branches,present,absent)==(31316,29726,1590),'complete carry obligation accounting')
total=0
for ri,seed in enumerate(d['seeds']):
 ck(seed['row']==stages[22]['states'][seed['old_index']],'same initial actual source prefix')
 domain={(x,y,z) for x in range(19) for y in range(19) for z in range(19) if not(ri==2 and x==0)}
 ck(len(seed['initial'])==len(domain) and {tuple(r['extras']) for r in seed['initial']}==domain,'complete admissible initial19-cubed family')
 for r in seed['initial']:target_check(r['target'],22,seed['old_index'],r['extras']);total+=1
ck(total==27075,'exact total admissible initial triples')
ck(all(not levels[k][53]['nodes'] for k in ['one','two','three']),'three empty final data layers')
own={f['module'] for f in idx['files']};seen=set()
for f in idx['files']:
 ck(all(i in seen for i in f['imports'] if i in own),'topological source order');seen.add(f['module'])
ck(len(idx['external_imports'])==65,'exact direct external import boundary')
report={'schema':'p196-three-depth-finite185-author-full-source-comparison-v1','status':'ALL_STATIC_COMPARISONS_PASS_NATIVE_NOT_INVOKED',
 'utility':pin(pathlib.Path(__file__).read_bytes()),'source_index':pin((G/'SOURCE_INDEX.json').read_bytes()),'public_api':pin((G/'PUBLIC_API.json').read_bytes()),
 'full_declarations':pin((G/'DECLARATIONS.json').read_bytes()),'full_partitions':pin((G/'PARTITIONS.json').read_bytes()),'data':pin((ROOT/'extraction_attempt01/RESULT_DATA.json').read_bytes()),
 'counts_by_category':dict(counts),'total_checks':sum(counts.values()),'source_counts':idx['counts'],
 'saved_edge_accounting':{'both_carries':branches,'present_links':present,'pending_absent_edge_rejections':absent},
 'claim_scope':'Only literal/source/API/data-reference completeness is checked here. The1590 absent edges require the full generated Fin2 partialEdgeB-plus-guard claims. No raw transition or recurrence is re-evaluated and no Lean proof is invoked. Independent review and native compilation remain pending.',
 'query_calls':0,'model_calls':0,'Lean_invocations':0}
(ROOT/'AUTHOR_COMPARISON.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':report['total_checks'],'report':pin((ROOT/'AUTHOR_COMPARISON.json').read_bytes()),'source_counts':idx['counts']}))
