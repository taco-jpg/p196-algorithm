#!/usr/bin/env python3
"""Whole finite proof-body templates and saved literal tables; no evaluator, generator or Lean run."""
import json, pathlib, hashlib, re
R=pathlib.Path('/workspace/scratch/494839441414/semantic_sparse_four_finite_review')
A=pathlib.Path('/workspace/scratch/494839441414/frontier_third_negative_certificate')
G=A/'generated'; NS='W20ScalarT240.Terminal22PersistentThreeColumnFourCut'; MOD='P196.'+NS; OLD='Terminal22PersistentTwoColumnFourCut'
checks=[]; records=[]
def ck(n,p):
 checks.append({'name':n,'pass':bool(p)})
 if not p: raise AssertionError(n)
def pin(x):
 if isinstance(x,str):x=x.encode()
 return {'git_blob':hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest(),'bytes':len(x),'sha256':hashlib.sha256(x).hexdigest()}
def load(p):return json.loads(p.read_text())
def save(n,v):
 s=json.dumps(v,ensure_ascii=False,indent=2)+'\n';(R/n).write_text(s);return pin(s)
idx=load(G/'SOURCE_INDEX.json');data=load(A/'extraction_attempt01/RESULT_DATA.json');part=load(G/'PARTITIONS.json');decl=load(G/'DECLARATIONS.json')
ck('exact extraction bytes',pin((A/'extraction_attempt01/RESULT_DATA.json').read_bytes())==idx['data'])
ck('exact literal partition source',part['data']==idx['data'])
D={r['declaration']['name']:r['declaration'] for r in decl['records']}
def expected(n,typ,body):
 d=D[n];ck('whole type:'+n,d['type']==typ);ck('whole proof/data body:'+n,d['body']==body);records.append({'name':n,'type':typ,'body':body,'source_full_pin':d['full_pin'],'status':'EXACT'})
def row(q):return '['+','.join(map(str,q))+']'
def rows(qs):return '['+',\n  '.join(map(row,qs))+']'
def tree(qs):
 if not qs:return '.empty'
 mid=len(qs)//2
 return '(.node '+tree(qs[:mid])+' '+row(qs[mid])+' '+tree(qs[mid+1:])+')'
def tup(xs):return xs[0] if len(xs)==1 else '⟨'+', '.join(xs)+'⟩'
def claim(kind,s,src):
 name={'one':'forestStepClaim','two':'projectedForestStepClaim','three':'tripleTreeStepClaim'}[kind]
 return f'{name} {s} {src} oneTree{s+1}'+('' if kind=='one' else f' twoTree{s+1}')+(f' threeTree{s+1}' if kind=='three' else '')+f' (oneGuard {s+1})'
def th(n,c,b):expected(n,'theorem '+n+' :\n    '+c,b)
levels={kind:{l['phase']:l for l in data[kind+'_levels']} for kind in ['one','two','three']}
phase_records=[]
expected('oneGuard','def oneGuard (s : Nat) (q : List Nat) : Bool',OLD+'.oneGuard s q')
for phase in part['phases']:
 s=phase['phase'];pr={'phase':s}
 for ki,kind in enumerate(['one','two','three']):
  qs=phase[kind+'_rows'];nodes=levels[kind][s]['nodes'];depth=17-(s-1)//4+ki+1
  ck('full saved literal row set:'+kind+str(s),qs==sorted(n['row'] for n in nodes))
  ck('unique rows:'+kind+str(s),len(qs)==len({tuple(q) for q in qs}))
  ck('row bounds/depth:'+kind+str(s),all(len(q)==depth and all(type(v)==int and 0<=v<=18 for v in q) for q in qs))
  ck('row count:'+kind+str(s),len(qs)==phase[kind+'_count'])
  pr[kind]={'count':len(qs),'complete_rows':qs,'literal_pin':pin(rows(qs)+'\n')}
 expected('aTree'+str(s),f'def aTree{s} : PrefixTree',tree(phase['one_rows']))
 expected('aAt'+str(s),f'def aAt{s} : List (List Nat)',f'members aTree{s}')
 expected('bTree'+str(s),f'def bTree{s} : PrefixTree',tree(phase['two_rows']))
 expected('bAt'+str(s),f'def bAt{s} : List (List Nat)',f'members bTree{s}')
 expected('oneTree'+str(s),f'def oneTree{s} : Forest',f'.join {OLD}.oneTree{s} (.leaf aTree{s})')
 expected('oneAt'+str(s),f'def oneAt{s} : List (List Nat)',f'forestMembers oneTree{s}')
 expected('twoTree'+str(s),f'def twoTree{s} : Forest',f'.join (.leaf {OLD}.twoTree{s}) (.leaf bTree{s})')
 expected('twoAt'+str(s),f'def twoAt{s} : List (List Nat)',f'forestMembers twoTree{s}')
 expected('threeTree'+str(s),f'def threeTree{s} : PrefixTree',tree(phase['three_rows']))
 expected('threeAt'+str(s),f'def threeAt{s} : List (List Nat)',f'members threeTree{s}')
 phase_records.append(pr)
for p in part['parts']:
 kind,s,n=p['kind'],p['phase'],p['part'];qs=part['phases'][s-22][kind+'_rows']
 ck('exact32-row partition:'+p['source'],p['rows']==qs[n*32:(n+1)*32] and 1<=len(p['rows'])<=32)
 expected(p['source'],'def '+p['source']+' : List (List Nat)',rows(p['rows']))
 c={'one':'forestStepClaim','two':'projectedForestStepClaim','three':'tripleTreeStepClaim'}[kind]
 th(p['theorem'],claim(kind,s,p['source']),'by\n  unfold '+c+'\n  decide +kernel')
for g in part['groups']:
 kind,s,n=g['kind'],g['phase'],g['group'];ps=[p for p in part['parts'] if p['kind']==kind and p['phase']==s and n*8<=p['part']<(n+1)*8]
 ck('exact grouped parts:'+g['source'],g['chunks']==[p['part'] for p in ps] and g['rows']==sum([p['rows'] for p in ps],[]) and 1<=len(ps)<=8)
 expected(g['source'],'def '+g['source']+' : List (List Nat)',' ++ '.join(p['source'] for p in ps))
 if len(ps)==1:b='by\n  intro c\n  exact '+ps[0]['theorem']+' c'
 else:b='by\n  intro c\n  simp only ['+g['source']+', List.all_append, Bool.and_eq_true]\n  exact '+tup([p['theorem']+' c' for p in ps])
 th(g['theorem'],claim(kind,s,g['source']),b)
for s in range(22,53):
 for kind,prefix in [('one','a'),('two','b'),('three','three')]:
  gs=[g for g in part['groups'] if g['kind']==kind and g['phase']==s]; src=prefix+'At'+str(s);pn=prefix+'Partition'+str(s);sn=prefix+'Step'+str(s)
  ck('complete partition coverage:'+pn,sum([g['rows'] for g in gs],[])==part['phases'][s-22][kind+'_rows'])
  expected(pn,'theorem '+pn+' : '+src+' =\n    '+(' ++ '.join(g['source'] for g in gs) if gs else '[]'),'by\n  '+('decide +kernel' if gs else 'rfl'))
  if not gs:b='by\n  intro c\n  rfl'
  elif len(gs)==1:b='by\n  intro c\n  rewrite ['+pn+']\n  exact '+gs[0]['theorem']+' c'
  else:b='by\n  intro c\n  rewrite ['+pn+']\n  simp only [List.all_append, Bool.and_eq_true]\n  exact '+tup([g['theorem']+' c' for g in gs])
  th(sn,claim(kind,s,src),b)
 one=f'''by
  have hprior : forestStepClaim {s} {OLD}.oneAt{s} oneTree{s+1} (oneGuard {s+1}) := by
    change forestStepClaim {s} {OLD}.oneAt{s} (.join {OLD}.oneTree{s+1} (.leaf aTree{s+1})) ({OLD}.oneGuard {s+1})
    exact PrefixTreeForest.extend_right {s} {OLD}.oneAt{s} {OLD}.oneTree{s+1} (.leaf aTree{s+1}) ({OLD}.oneGuard {s+1}) {OLD}.oneStep{s}
  change forestStepClaim {s} ({OLD}.oneAt{s} ++ aAt{s}) oneTree{s+1} (oneGuard {s+1})
  exact PrefixTreeForest.append_sources {s} {OLD}.oneAt{s} aAt{s} oneTree{s+1} (oneGuard {s+1}) hprior aStep{s}'''
 th('oneStep'+str(s),claim('one',s,'oneAt'+str(s)),one)
 two=f'''by
  have hprior : projectedForestStepClaim {s} {OLD}.twoAt{s} oneTree{s+1} twoTree{s+1} (oneGuard {s+1}) := by
    change projectedForestStepClaim {s} {OLD}.twoAt{s} (.join {OLD}.oneTree{s+1} (.leaf aTree{s+1})) (.join (.leaf {OLD}.twoTree{s+1}) (.leaf bTree{s+1})) ({OLD}.oneGuard {s+1})
    have h0 := from_projected_tree_step {s} {OLD}.twoAt{s} {OLD}.oneTree{s+1} {OLD}.twoTree{s+1} ({OLD}.oneGuard {s+1}) {OLD}.twoStep{s}
    exact extend_projected_forests {s} {OLD}.twoAt{s} {OLD}.oneTree{s+1} (.leaf {OLD}.twoTree{s+1}) (.leaf aTree{s+1}) (.leaf bTree{s+1}) ({OLD}.oneGuard {s+1}) h0
  change projectedForestStepClaim {s} ({OLD}.twoAt{s} ++ bAt{s}) oneTree{s+1} twoTree{s+1} (oneGuard {s+1})
  exact append_projected_sources {s} {OLD}.twoAt{s} bAt{s} oneTree{s+1} twoTree{s+1} (oneGuard {s+1}) hprior bStep{s}'''
 th('twoStep'+str(s),claim('two',s,'twoAt'+str(s)),two)
expected('seed','def seed (i : Fin 4) : List Nat','('+rows([s['row'] for s in data['seeds']])+' : List (List Nat)).getD i.val []')
def sc(i,x):
 return f'(forestContains (seed {i} ++ [{x}]) oneTree22 ||\n      (forestContains (seed {i} ++ [{x},y.val]) twoTree22 ||\n        contains (seed {i} ++ [{x},y.val,z.val]) threeTree22))=true'
ck('complete75 seed pairs',[(q['i'],q['x']) for q in part['seed_cases']]==[(i,x) for i in range(4) for x in range(19) if (i,x)!=(2,0)])
for q in part['seed_cases']:
 ck('361 full y/z seed choices:'+q['theorem'],q['closed_cases']==361)
 expected(q['theorem'],'theorem '+q['theorem']+' : ∀ y z : Fin 19,\n    '+sc('⟨'+str(q['i'])+',by decide⟩',str(q['x'])),'by\n  decide +kernel')
seedbody='by\n  have hi : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega\n  rcases hi with hi | hi | hi | hi\n'
for i in range(4):
 seedbody+=f'  · have hiEq : i=(⟨{i},by decide⟩ : Fin 4) := Fin.ext hi\n    subst i\n'
 seedbody+='    have hx : '+' ∨ '.join('x.val='+str(x) for x in range(19))+' := by omega\n'
 seedbody+='    rcases hx with '+' | '.join(['hx']*19)+'\n'
 for x in range(19):
  seedbody+=f'    · have hxEq : x=(⟨{x},by decide⟩ : Fin 19) := Fin.ext hx\n      subst x\n'
  seedbody+='      exact False.elim ((hc rfl) rfl)\n' if (i,x)==(2,0) else f'      exact seedCase{i}_{x:03d} y z\n'
expected('seed_triple_cover','theorem seed_triple_cover (i : Fin 4) (x y z : Fin 19)\n    (hc : i.val=2 → x.val≠0) :\n    '+sc('i','x.val'),seedbody.rstrip())
for n in ['One','Two','Three']:expected('empty'+n+'53','theorem empty'+n+'53 : '+n.lower()+'At53=[]','by\n  rfl')
ck('all1925 complete bodies covered',len(records)==1925 and {r['name'] for r in records}==set(D))
ck('exact530 parts108 groups75 seed proofs',len(part['parts'])==530 and len(part['groups'])==108 and len(part['seed_cases'])==75)
# Header/command gaps are checked independently of declaration metadata.
by_module={}
for r in decl['records']:by_module.setdefault(r['module'],[]).append(r)
for f in idx['files']:
 t=(G/f['path']).read_text(); rs=sorted(by_module[f['module']],key=lambda r:r['declaration']['source_span']['start'])
 header='\n'.join('import '+m for m in f['imports'])+'\n\nnamespace '+NS+'\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest\nopen PrefixTreeMixedDepth PrefixTreeThreeDepth\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n'
 ck('whole exact file header:'+f['module'],t[:rs[0]['declaration']['source_span']['start']]==header)
 pos=rs[0]['declaration']['source_span']['start']; gaps=[]
 for r in rs:
  z=r['declaration']['source_span']; gaps.append(t[pos:z['start']]);pos=z['end']
 gaps.append(t[pos:]);other=''.join(gaps)
 expected_commands='\n'.join('#print axioms '+n.rsplit('.',1)[-1] for n in f['axiom_names'])+'\nend '+NS
 ck('no hidden commands:'+f['module'],'\n'.join(l for l in other.splitlines() if l.strip())==expected_commands.lstrip('\n'))
components=[]
for j in range(0,len(records),400):
 n=f'BODY_TEMPLATES_{j//400:02d}.json';components.append({'path':n,'pin':save(n,{'schema':'p196-sparse-four-complete-body-template-comparison-v1','records':records[j:j+400]})})
components.append({'path':'FULL_TREE_ROWS.json','pin':save('FULL_TREE_ROWS.json',{'schema':'p196-sparse-four-full-literal-tree-row-comparison-v1','phases':phase_records})})
v={'schema':'p196-sparse-four-source-body-and-row-review-v1','status':'PASS_WHOLE_BODIES_AND_SAVED_ROW_IDENTITIES','checks':len(checks),'results':checks,'components':components,'counts':idx['counts'],'qualification':'Every complete finite declaration body/type is compared with explicit generic proof templates and exact saved literals. Neither the author generator nor a transition/recurrence/Lean evaluator was executed. Arithmetic closed certificates remain NOT_INVOKED.'}
p=save('BODY_TEMPLATE_COMPARISON.json',v);print(json.dumps({'status':v['status'],'checks':len(checks),'pin':p,'components':components}))
