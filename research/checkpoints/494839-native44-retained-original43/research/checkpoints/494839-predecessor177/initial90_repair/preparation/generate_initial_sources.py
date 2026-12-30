"""Serialize saved incoming rows and finite Lean obligations, without evaluating them.
Every source coefficient and inward bit is universally quantified in the emitted
finite statements. No recurrence, image enumeration, search or Lean process runs.
"""
import collections, hashlib, json, re
from pathlib import Path

ROOT=Path('/dev/shm/semantic_preimage171_earlier_closure/selected16_initial_provider')
EX=Path('/workspace/scratch/494839441414/frontier_selected16_early_graph_execution01')
OUT=ROOT/'generated';SRC=OUT/'source/P196/W20ScalarT240'
SRC.mkdir(parents=True,exist_ok=True)
NS='W20ScalarT240.Terminal22Selected16InitialCoverage'
BASE='P196.W20ScalarT240.'
STEM='Terminal22Selected16InitialCoverage'
EAR='Terminal22Preimage171Earlier'
def pin(raw):
 if isinstance(raw,str):raw=raw.encode()
 return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def dump(p,v):p.write_text(json.dumps(v,indent=2)+'\n')
def row(q):return '['+','.join(map(str,q))+']'
def tree(qs):
 if not qs:return '.empty'
 m=len(qs)//2
 return '(.node '+tree(qs[:m])+' '+row(qs[m])+' '+tree(qs[m+1:])+')'
def header(imports):
 return ''.join('import '+x+'\n' for x in dict.fromkeys(imports))+'\nnamespace '+NS+'\nopen ExceptionalPrefix PrefixTreeMembership PrefixTreeForest\nopen Terminal22Selected220IncomingCover\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n'
files=[]
def emit(suffix,imports,body):
 module=BASE+STEM+suffix;path=SRC/(STEM+suffix+'.lean.txt')
 text=header(imports)+body+'end '+NS+'\n'
 if suffix.startswith('Bound'):text=text.replace('open Terminal22Selected220IncomingCover\n','')
 path.write_text(text)
 prints=re.findall(r'^#print axioms (\S+)',text,re.M)
 files.append({'module':module,'path':str(path.relative_to(OUT)),'pin':pin(text),'imports':list(dict.fromkeys(imports)),
               'printed_declarations':[NS+'.'+n for n in prints],'status':'SOURCE_ONLY_NOT_INVOKED'})
def statement(name,typ,proof):return 'theorem '+name+' :\n    '+typ+' := by\n'+proof+'\n#print axioms '+name+'\n\n'
def raw(i,u,v,w='w.val',eta='eta.val'):
 return '(partialRaw 21 (sourcePrefix ('+str(i)+':Fin 4)++['+u+','+v+','+w+']) '+eta+')'
def bool_cover(i,q):
 return '(forestContains ('+q+'.take 13) '+EAR+'.oneTree22 ||\n      (forestContains ('+q+'.take 14) '+EAR+'.twoTree22 ||\n        forestContains '+q+' incomingForest'+str(i)+'))=true'
def linked(i,u,v):return '('+u+'+('+v+'+(w.val+eta.val)/10)/10)/10=caseCarry ('+str(i)+':Fin 4)'
def finite_cases(var):
 return '  have h'+var+' : '+var+'.val≤18 := Nat.le_of_lt_succ '+var+'.isLt\n'+\
  '  have alternatives : '+' ∨ '.join(var+'.val='+str(j) for j in range(19))+' := by omega\n'+\
  '  rcases alternatives with '+' | '.join('h'+str(j) for j in range(19))+'\n'

saved=read(EX/'RETAINED_INCOMING_CONTEXTS.json');contexts={x['id']:x for x in saved['incoming_contexts']}
preimages={x['preimage']:x for x in saved['incoming_preimages']};cases=saved['original_case_join']
residual=collections.defaultdict(list)
for x in read(ROOT/'UNBOUND_OMITTED_TRIPLES.json'):residual[x['preimage']].append(x['prefix'])
literal_data=[]
for c in cases:
 i=c['case_index'];p=preimages[c['preimage_id']];ctx=contexts[p['context']]
 qs=[c['row22_take12']+[ctx['triples'][j][x] for x in ['x22','y22','z22']] for j in p['candidate_indices']]
 assert len(qs)==len(set(map(tuple,qs)))
 rem=residual[p['preimage']]
 assert len(rem)==len(set(map(tuple,rem))) and not set(map(tuple,qs))&set(map(tuple,rem))
 assert all(len(q)==15 and all(isinstance(n,int) and 0<=n<=18 for n in q) for q in qs+rem)
 qs=sorted(qs);rem=sorted(rem)
 body='def candidateTree'+str(i)+' : PrefixTree :=\n  '+tree(qs)+'\n\n'
 body+='def residualTree'+str(i)+' : PrefixTree :=\n  '+tree(rem)+'\n\n'
 body+='def incomingForest'+str(i)+' : Forest :=\n  .join (.leaf candidateTree'+str(i)+') (.leaf residualTree'+str(i)+')\n\n'
 body+='def candidateRows'+str(i)+' : List (List Nat) := members candidateTree'+str(i)+'\n\n'
 body+='def residualRows'+str(i)+' : List (List Nat) := members residualTree'+str(i)+'\n\n'
 if i==0:body+=statement('residual_zero_empty','residualRows0=[]','  rfl\n')
 emit('Trees'+str(i),[BASE+STEM+'Defs',BASE+EAR+'Tree22'],body)
 literal_data.append({'case':i,'preimage':p['preimage'],'context':p['context'],'candidate_count':len(qs),'residual_count':len(rem),
                      'candidate_rows':qs,'residual_rows':rem,'candidate_indices':p['candidate_indices']})

for i in range(4):
 for u in range(19):
  body=''
  for v in range(19):
   name='cover_'+str(i)+'_'+str(u).zfill(2)+'_'+str(v).zfill(2)
   typ='∀ w : Fin 19, ∀ eta : Fin 2,\n      '+linked(i,str(u),str(v))+' →\n      '+bool_cover(i,raw(i,str(u),str(v)))
   body+=statement(name,typ,'  decide +kernel\n')
  name='cover_'+str(i)+'_'+str(u).zfill(2)
  typ='∀ v w : Fin 19, ∀ eta : Fin 2,\n      '+linked(i,str(u),'v.val')+' →\n      '+bool_cover(i,raw(i,str(u),'v.val'))
  proof='  intro v w eta\n'+finite_cases('v')
  for v in range(19):proof+='  · simpa only [h'+str(v)+'] using (cover_'+str(i)+'_'+str(u).zfill(2)+'_'+str(v).zfill(2)+' w eta)\n'
  body+=statement(name,typ,proof)
  emit('Case'+str(i)+'Source'+str(u).zfill(2),[BASE+STEM+'Trees'+str(i)],body)

for i in range(4):
 body='';q=raw(i,'u.val','v.val')
 typ='∀ u v w : Fin 19, ∀ eta : Fin 2,\n      '+linked(i,'u.val','v.val')+' →\n      '+bool_cover(i,q)
 proof='  intro u v w eta\n'+finite_cases('u')
 for u in range(19):proof+='  · simpa only [h'+str(u)+'] using (cover_'+str(i)+'_'+str(u).zfill(2)+' v w eta)\n'
 body+=statement('incoming_cover_'+str(i),typ,proof)
 typ='∀ u v w : Fin 19, ∀ eta : Fin 2,\n      '+linked(i,'u.val','v.val')+' →\n      '+q+'.take 13∈forestMembers '+EAR+'.oneTree22 ∨\n      '+q+'.take 14∈forestMembers '+EAR+'.twoTree22 ∨\n      '+q+'∈forestMembers incomingForest'+str(i)
 proof='  intro u v w eta hlinked\n  have certificate := incoming_cover_'+str(i)+' u v w eta hlinked\n'
 proof+='  cases hOne : forestContains ('+q+'.take 13) '+EAR+'.oneTree22 with\n'
 proof+='  | true => exact Or.inl (forest_contains_mem _ _ hOne)\n  | false =>\n'
 proof+='    cases hTwo : forestContains ('+q+'.take 14) '+EAR+'.twoTree22 with\n'
 proof+='    | true => exact Or.inr (Or.inl (forest_contains_mem _ _ hTwo))\n    | false =>\n'
 proof+='      have hThree : forestContains '+q+' incomingForest'+str(i)+'=true := by\n'
 proof+='        simpa only [hOne,hTwo,Bool.false_or] using certificate\n'
 proof+='      exact Or.inr (Or.inr (forest_contains_mem _ _ hThree))\n'
 body+=statement('incoming_membership_'+str(i),typ,proof)
 body+='theorem caps_initial_cover_'+str(i)+'\n'
 body+='    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n'
 body+='    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)\n'
 body+='    (hcase : CaseFacts rows b ('+str(i)+':Fin 4)) :\n'
 body+='    (rows.getD (b+22) []).take 13∈forestMembers '+EAR+'.oneTree22 ∨\n'
 body+='      (rows.getD (b+22) []).take 14∈forestMembers '+EAR+'.twoTree22 ∨\n'
 body+='      (rows.getD (b+22) []).take 15∈forestMembers incomingForest'+str(i)+' := by\n'
 body+='  exact Terminal22Selected220Early.caps_initial_triple_cover width rows hc b hb hw15\n'
 body+='    ('+str(i)+':Fin 4) hcase (forestMembers '+EAR+'.oneTree22)\n'
 body+='    (forestMembers '+EAR+'.twoTree22) (forestMembers incomingForest'+str(i)+')\n'
 body+='    incoming_membership_'+str(i)+'\n\n#print axioms caps_initial_cover_'+str(i)+'\n\n'
 emit('Case'+str(i),[BASE+STEM+'Case'+str(i)+'Source'+str(u).zfill(2) for u in range(19)],body)

bound=collections.defaultdict(set)
for line in open(ROOT/'SHORTER_PROVIDER_COMPARISON.jsonl'):
 r=json.loads(line)
 for b in r['bindings']:
  if not b['forced']:
   assert b['forest']==('W20ScalarT240.'+EAR+'.oneTree'+str(r['state']['phase']))
   bound[r['state']['phase']].add(tuple(r['state']['prefix'][:b['take']]))
for s,qs in sorted(bound.items()):
 body='def coveredRows'+str(s)+' : List (List Nat) :=\n  ['+','.join(row(q) for q in sorted(qs))+']\n\n'
 body+=statement('covered_rows_'+str(s),
   '(coveredRows'+str(s)+'.all (fun q => forestContains q '+EAR+'.oneTree'+str(s)+'))=true','  decide +kernel\n')
 body+='theorem covered_rows_mem_'+str(s)+' (q : List Nat) (hq : q∈coveredRows'+str(s)+') :\n'
 body+='    q∈forestMembers '+EAR+'.oneTree'+str(s)+' := by\n'
 body+='  exact forest_contains_mem _ _ (List.all_eq_true.mp covered_rows_'+str(s)+' q hq)\n\n'
 body+='#print axioms covered_rows_mem_'+str(s)+'\n\n'
 emit('Bound'+str(s),[BASE+EAR+'Tree'+str(s)],body)

body='/-- All universal incoming cover statements above still retain the residual\n'
body+='trees. No theorem here removes an unbound residual or external memo stop. -/\n'
body+='def unresolvedResidualRows : List (List Nat) :=\n  residualRows1++residualRows2++residualRows3\n\n'
emit('Finite',[BASE+STEM+'Case'+str(i) for i in range(4)]+[BASE+STEM+'Bound'+str(s) for s in sorted(bound)],body)

defs=Path('/dev/shm/semantic_preimage171_earlier_closure/initial_coverage/source/P196/W20ScalarT240/'+STEM+'Defs.lean.txt')
t=defs.read_text();assert pin(t)['git_blob']=='0f9471056b56db1cf4027cd644432ab995d9b75f'
(SRC/defs.name).write_text(t)
files.insert(0,{'module':BASE+STEM+'Defs','path':str((SRC/defs.name).relative_to(OUT)), 'pin':pin(t),
 'imports':re.findall(r'^import (\S+)',t,re.M),'printed_declarations':[],'status':'SOURCE_ONLY_NOT_INVOKED'})
counts={'sources':len(files),'closed_fixed_source_pairs':4*19*19,'universally_quantified_tail_and_inlet_per_piece':38,
        'case_source_unions':4*19,'candidate_rows':sum(x['candidate_count'] for x in literal_data),
        'unresolved_residual_rows':sum(x['residual_count'] for x in literal_data),'bound_shorter_prefixes':sum(map(len,bound.values())),
        'prints':sum(len(x['printed_declarations']) for x in files)}
dump(OUT/'LITERAL_DATA.json',{'cases':literal_data,'bound_shorter_rows':{s:sorted(q) for s,q in bound.items()},
 'qualification':'Exact projection of retained incoming-context outputs and source-literal membership; no image formula was evaluated by this generator.'})
dump(OUT/'SOURCE_INDEX.json',{'schema':'p196-selected16-initial-and-shorter-source-index-v1','status':'SOURCE_ONLY_WITH_EXPLICIT_RESIDUAL_OBLIGATIONS',
 'namespace':NS,'generator':pin(Path(__file__).read_bytes()),'original_result':pin((EX/'RESULT.json').read_bytes()),
 'literal_data':pin((OUT/'LITERAL_DATA.json').read_bytes()),'records':files,'build_order':[x['module'] for x in files],
 'counts':counts,'qualification':['All emitted finite certificates remain uninvoked.','Universal source inputs replace no actual witness with a representative.',
 'The 2740 residual rows and all unbound provider states remain explicit; no exclusion follows from absence.'],
 'actions':{'recurrence_evaluations':0,'incoming_enumerations':0,'feasibility_queries':0,'Lean_invocations':0}})
print(json.dumps(counts,indent=2))
