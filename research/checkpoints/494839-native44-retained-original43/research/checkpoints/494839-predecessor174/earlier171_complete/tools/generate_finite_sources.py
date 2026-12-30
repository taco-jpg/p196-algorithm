"""Pure text serialization of one completed saved-negative extraction.
No recurrence, feasibility routine, Lean process, or old proof is evaluated.
"""
from pathlib import Path
import json, hashlib, re

ROOT=Path('/dev/shm/semantic_preimage171_earlier_closure')
DATA=ROOT/'extraction_attempt01/RESULT_DATA.json'
OUT=ROOT/'generated'
SOURCE=OUT/'source/P196/W20ScalarT240'
PREFIX='Terminal22Preimage171Earlier'
NS='W20ScalarT240.'+PREFIX
OLD='Terminal22PersistentThreeColumnFourCut'
MOD='P196.W20ScalarT240.'
PART=32
FILES={}
PARTITIONS=[]
PUBLIC=[]

def pin(raw):
 if isinstance(raw,str):raw=raw.encode()
 return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
raw=DATA.read_bytes()
assert pin(raw)=={'git_blob':'2bb1799dc9b9f8a744438850cb8f3be464587eb7','bytes':1577968,'sha256':'631ec2f785febeb64d1a1c9e5e11352c354d6607bc76ae96b502e8c275cc2b27'}
D=json.loads(raw)
assert D['counts']['new_one_states']==1971 and D['counts']['new_two_states']==22
assert D['forced_counts']['one_states']==28 and D['forced_counts']['two_states']==538
assert D['final_phase']==53 and D['new_feasibility_queries']==0
one={l['phase']:l for l in D['one_levels']}
two={l['phase']:l for l in D['two_levels']}
f1={l['phase']:l for l in D['forced_one_levels']}
f2={l['phase']:l for l in D['forced_two_levels']}

def row(q):return '['+','.join(map(str,q))+']'
def rows(qs):return '['+','.join(row(q) for q in qs)+']'
def tree(qs):
 if not qs:return '.empty'
 k=len(qs)//2
 return '(.node '+tree(qs[:k])+' '+row(qs[k])+' '+tree(qs[k+1:])+')'
def ordered(nodes):
 qs=sorted(n['row'] for n in nodes)
 assert len(qs)==len({tuple(q) for q in qs})
 return qs
def chain(names):
 if not names:return '[]'
 out=names[-1]
 for n in reversed(names[:-1]):out='('+n+' ++ '+out+')'
 return out
def header(imports):
 return ''.join('import '+MOD+i+'\n' for i in dict.fromkeys(imports))+'\nnamespace '+NS+'\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest\nopen PrefixTreeMixedDepth PrefixTreeThreeDepth\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n'
def emit(suffix,imports,body):
 name=PREFIX+suffix
 text=header(imports)+body+'\nend '+NS+'\n'
 FILES[name]=text
 return name
def audit(name):return '#print axioms '+name+'\n'
def statement(name,typ,proof,private=False):
 PUBLIC.append({'name':name,'type':typ,'private':private})
 return ('private ' if private else '')+'theorem '+name+' :\n    '+typ+' := by\n'+proof+'\n'+audit(name)+'\n'
def definition(name,typ,value):return 'def '+name+' : '+typ+' :=\n  '+value+'\n\n'
def fstem(layer,s,code):return ('fOne' if layer==1 else 'fTwo')+str(s)+'_'+str(code)
def fullstem(layer,s,code):return ('forcedOne' if layer==1 else 'forcedTwo')+str(s)+'_'+str(code)
def forced_dest(layer,s,code):
 if s==24:return ('oneTree' if layer==1 else 'twoTree')+'25'
 return fullstem(layer,s+1,code//2)+'Tree'
def fgroups(layer,s):
 levels=f1 if layer==1 else f2
 return {code:ordered([n for n in levels[s]['nodes'] if n['remaining_code']==code])
         for code in sorted({n['remaining_code'] for n in levels[s]['nodes']})}

guard=(ROOT/(PREFIX+'Guards.lean.txt')).read_text()
assert pin(guard)['git_blob']=='6e080a03c6cb910f8e94a9e4838f5d491da7e4f2'
FILES[PREFIX+'Guards']=guard

for s in range(22,54):
 body=''
 for tag,levels in [('a',one),('b',two)]:
  body+=definition(tag+'Tree'+str(s),'PrefixTree',tree(ordered(levels[s]['nodes'])))
  body+=definition(tag+'At'+str(s),'List (List Nat)','members '+tag+'Tree'+str(s))
 body+=definition('oneTree'+str(s),'Forest','.join '+OLD+'.oneTree'+str(s)+' (.leaf aTree'+str(s)+')')
 body+=definition('oneAt'+str(s),'List (List Nat)','forestMembers oneTree'+str(s))
 body+=definition('twoTree'+str(s),'Forest','.join '+OLD+'.twoTree'+str(s)+' (.leaf bTree'+str(s)+')')
 body+=definition('twoAt'+str(s),'List (List Nat)','forestMembers twoTree'+str(s))
 emit('Tree'+str(s),[PREFIX+'Guards',OLD+'Tree'+str(s)],body)

def parts_and_aggregate(s,tag,qs,claim,fullsrc):
 body='';names=[];part_thms=[]
 for k in range(0,len(qs),PART):
  idx=k//PART;nm=tag+'Rows'+str(s)+'_'+str(idx).zfill(3);th=tag+'Part'+str(s)+'_'+str(idx).zfill(3)
  section=qs[k:k+PART];names.append(nm);part_thms.append(th)
  body+=definition(nm,'List (List Nat)',rows(section))
  body+=statement(th,claim(nm),'  decide +kernel\n')
  PARTITIONS.append({'phase':s,'tag':tag,'index':idx,'rows':section,'claim':claim(nm),'theorem':th})
 pn=tag+'Partition'+str(s)
 body+=statement(pn,fullsrc+' = '+chain(names),'  '+('rfl' if not names else 'decide +kernel')+'\n')
 sn=tag+'NewStep'+str(s)
 if not names:proof='  intro eta\n  rfl\n'
 elif len(names)==1:proof='  intro eta\n  rewrite ['+pn+']\n  exact '+part_thms[0]+' eta\n'
 else:proof='  intro eta\n  rewrite ['+pn+']\n  simp only [List.all_append, Bool.and_eq_true, and_assoc]\n  exact ⟨'+','.join(x+' eta' for x in part_thms)+'⟩\n'
 body+=statement(sn,claim(fullsrc),proof)
 return body,sn

for s in range(22,53):
 t=s+1
 ca=lambda src:'forestStepClaim '+str(s)+' '+src+' oneTree'+str(t)+' (oneGuard '+str(t)+')'
 cb=lambda src:'projectedForestStepClaim '+str(s)+' '+src+' oneTree'+str(t)+' twoTree'+str(t)+' (oneGuard '+str(t)+')'
 body,astep=parts_and_aggregate(s,'a',ordered(one[s]['nodes']),ca,'aAt'+str(s))
 q,bstep=parts_and_aggregate(s,'b',ordered(two[s]['nodes']),cb,'bAt'+str(s));body+=q
 proof='  have prior : '+ca(OLD+'.oneAt'+str(s))+' := by\n'
 proof+='    change forestStepClaim '+str(s)+' '+OLD+'.oneAt'+str(s)+' (.join '+OLD+'.oneTree'+str(t)+' (.leaf aTree'+str(t)+')) ('+OLD+'.oneGuard '+str(t)+')\n'
 proof+='    exact PrefixTreeForest.extend_right '+str(s)+' '+OLD+'.oneAt'+str(s)+' '+OLD+'.oneTree'+str(t)+' (.leaf aTree'+str(t)+') ('+OLD+'.oneGuard '+str(t)+') '+OLD+'.oneStep'+str(s)+'\n'
 proof+='  change forestStepClaim '+str(s)+' ('+OLD+'.oneAt'+str(s)+' ++ aAt'+str(s)+') oneTree'+str(t)+' (oneGuard '+str(t)+')\n'
 proof+='  exact PrefixTreeForest.append_sources '+str(s)+' '+OLD+'.oneAt'+str(s)+' aAt'+str(s)+' oneTree'+str(t)+' (oneGuard '+str(t)+') prior '+astep+'\n'
 body+=statement('oneStep'+str(s),ca('oneAt'+str(s)),proof)
 proof='  have prior : '+cb(OLD+'.twoAt'+str(s))+' := by\n'
 proof+='    change projectedForestStepClaim '+str(s)+' '+OLD+'.twoAt'+str(s)+' (.join '+OLD+'.oneTree'+str(t)+' (.leaf aTree'+str(t)+')) (.join '+OLD+'.twoTree'+str(t)+' (.leaf bTree'+str(t)+')) ('+OLD+'.oneGuard '+str(t)+')\n'
 proof+='    exact extend_projected_forests '+str(s)+' '+OLD+'.twoAt'+str(s)+' '+OLD+'.oneTree'+str(t)+' '+OLD+'.twoTree'+str(t)+' (.leaf aTree'+str(t)+') (.leaf bTree'+str(t)+') ('+OLD+'.oneGuard '+str(t)+') '+OLD+'.twoStep'+str(s)+'\n'
 proof+='  change projectedForestStepClaim '+str(s)+' ('+OLD+'.twoAt'+str(s)+' ++ bAt'+str(s)+') oneTree'+str(t)+' twoTree'+str(t)+' (oneGuard '+str(t)+')\n'
 proof+='  exact append_projected_sources '+str(s)+' '+OLD+'.twoAt'+str(s)+' bAt'+str(s)+' oneTree'+str(t)+' twoTree'+str(t)+' (oneGuard '+str(t)+') prior '+bstep+'\n'
 body+=statement('twoStep'+str(s),cb('twoAt'+str(s)),proof)
 emit('Step'+str(s),[PREFIX+'Tree'+str(s),PREFIX+'Tree'+str(t),OLD+'Step'+str(s)],body)


for s in range(22,25):
 body=''
 for layer in [1,2]:
  for code,qs in fgroups(layer,s).items():
   short=fstem(layer,s,code);full=fullstem(layer,s,code)
   body+=definition(short+'Tree','PrefixTree',tree(qs))
   body+=definition(short+'At','List (List Nat)','members '+short+'Tree')
   base=('oneTree' if layer==1 else 'twoTree')+str(s)
   body+=definition(full+'Tree','Forest','.join '+base+' (.leaf '+short+'Tree)')
   body+=definition(full+'At','List (List Nat)','forestMembers '+full+'Tree')
 emit('ForcedTrees'+str(s),[PREFIX+'Tree'+str(s)],body)

for s in range(22,25):
 t=s+1;body=''
 for layer in [1,2]:
  for code,qs in fgroups(layer,s).items():
   short=fstem(layer,s,code);full=fullstem(layer,s,code)
   required=code%2;dst=forced_dest(layer,s,code)
   if layer==1:
    claim=lambda src:'forcedOneStepClaim '+str(s)+' '+str(required)+' '+src+' '+dst
   else:
    claim=lambda src:'forcedTwoStepClaim '+str(s)+' '+str(required)+' '+src+' oneTree'+str(t)+' '+dst
   q,leafstep=parts_and_aggregate(s,('fOneCode' if layer==1 else 'fTwoCode')+str(code),qs,claim,short+'At')
   body+=q
   base=('oneAt' if layer==1 else 'twoAt')+str(s)
   proof='  have prior : '+claim(base)+' := by\n'
   proof+='    intro eta\n    apply List.all_eq_true.mpr\n    intro q hq\n    simp only [decide_eq_true_eq]\n    intro _ he hg\n'
   oldstep=('oneStep' if layer==1 else 'twoStep')+str(s)
   proof+='    have certificate := of_decide_eq_true\n      (List.all_eq_true.mp ('+oldstep+' eta) q hq)\n'
   if s==24:
    proof+='    exact certificate he hg\n'
   elif layer==1:
    nxt=fstem(layer,t,code//2)
    proof+='    change (forestContains ((partialRaw '+str(s)+' q eta.val).drop (advance '+str(s)+')) oneTree'+str(t)+' ||\n'
    proof+='      forestContains ((partialRaw '+str(s)+' q eta.val).drop (advance '+str(s)+')) (.leaf '+nxt+'Tree))=true\n'
    proof+='    simp only [certificate he hg,Bool.true_or]\n'
   else:
    nxt=fstem(layer,t,code//2)
    rawq='((partialRaw '+str(s)+' q eta.val).drop (advance '+str(s)+'))'
    proof+='    have hEither := certificate he hg\n'
    proof+='    change (forestContains (trimLast '+rawq+') oneTree'+str(t)+' ||\n'
    proof+='      (forestContains '+rawq+' twoTree'+str(t)+' ||\n'
    proof+='       forestContains '+rawq+' (.leaf '+nxt+'Tree)))=true\n'
    proof+='    cases hOne : forestContains (trimLast '+rawq+') oneTree'+str(t)+' with\n'
    proof+='    | true => simp only [hOne,Bool.true_or]\n'
    proof+='    | false =>\n      have hTwo : forestContains '+rawq+' twoTree'+str(t)+'=true := by\n'
    proof+='        simpa only [hOne,Bool.false_or] using hEither\n'
    proof+='      simp only [hTwo,Bool.true_or,Bool.or_true]\n'
   proof+='  change '+claim('('+base+' ++ '+short+'At)')+'\n'
   proof+='  intro eta\n  simp only [List.all_append,Bool.and_eq_true]\n'
   proof+='  exact ⟨prior eta,'+leafstep+' eta⟩\n'
   body+=statement(full+'Step',claim(full+'At'),proof)
 imports=[PREFIX+'ForcedTrees'+str(s),PREFIX+'Step'+str(s)]
 if s<24:imports.append(PREFIX+'ForcedTrees'+str(t))
 emit('ForcedStep'+str(s),imports,body)

def raw_seed(u,v='v.val',eta='eta.val'):
 return '(partialRaw 21 (preimage21++['+u+','+v+']) '+eta+')'

body=''
for u in range(19):
 raw=raw_seed(str(u))
 typ='∀ v : Fin 19, ∀ eta : Fin 2,\n      ('+str(u)+'+(v.val+eta.val)/10)/10=0 →\n      (forestContains ('+raw+'.take 13) oneTree22 ||\n        forestContains '+raw+' forcedTwo22_6Tree)=true'
 body+=statement('pairCoverSource'+str(u).zfill(2),typ,'  decide +kernel\n')
emit('SeedCases',[PREFIX+'ForcedTrees22'],body)

body=''
for code,name in [(0,'seed_one_zero'),(1,'seed_one_one')]:
 typ='∀ x : Fin 19, forestContains (seed22++[x.val]) '+fullstem(1,22,code)+'Tree=true'
 body+=statement(name,typ,'  decide +kernel\n')
raw=raw_seed('u.val')
typ='∀ u v : Fin 19, ∀ eta : Fin 2,\n      (u.val+(v.val+eta.val)/10)/10=0 →\n      (forestContains ('+raw+'.take 13) oneTree22 ||\n        forestContains '+raw+' forcedTwo22_6Tree)=true'
proof='  intro u v eta\n  have hu : u.val≤18 := Nat.le_of_lt_succ u.isLt\n'
proof+='  have cases : '+' ∨ '.join('u.val='+str(i) for i in range(19))+' := by omega\n'
proof+='  rcases cases with '+' | '.join('h'+str(i) for i in range(19))+'\n'
for u in range(19):
 proof+='  · simpa only [h'+str(u)+'] using (pairCoverSource'+str(u).zfill(2)+' v eta)\n'
body+=statement('seed_two_cover_six',typ,proof)
body+=statement('initial_two_codes_agree','forcedTwo22_7Tree=forcedTwo22_6Tree','  rfl\n')
typ7=typ.replace('forcedTwo22_6Tree','forcedTwo22_7Tree')
body+=statement('seed_two_cover_seven',typ7,'  simpa only [initial_two_codes_agree] using seed_two_cover_six\n')
for code,nm in [(6,'six'),(7,'seven')]:
 typ='∀ u v : Fin 19, ∀ eta : Fin 2,\n      (u.val+(v.val+eta.val)/10)/10=0 →\n      '+raw+'.take 13∈oneAt22 ∨\n        '+raw+'∈'+fullstem(2,22,code)+'At'
 proof='  intro u v eta hlinked\n  have hEither := seed_two_cover_'+nm+' u v eta hlinked\n'
 proof+='  cases hOne : forestContains ('+raw+'.take 13) oneTree22 with\n'
 proof+='  | true => exact Or.inl (forest_contains_mem _ _ hOne)\n'
 proof+='  | false =>\n    have hTwo : forestContains '+raw+' '+fullstem(2,22,code)+'Tree=true := by\n'
 proof+='      simpa only [hOne,Bool.false_or] using hEither\n'
 proof+='    exact Or.inr (forest_contains_mem _ _ hTwo)\n'
 body+=statement('seed_pair_membership_'+nm,typ,proof)
emit('Seeds',[PREFIX+'SeedCases'],body)

body=statement('empty_one_53','oneAt53=[]','  rfl\n')
body+=statement('empty_two_53','twoAt53=[]','  rfl\n')
emit('Finite',[PREFIX+'Seeds']+[PREFIX+'Step'+str(s) for s in range(22,53)]+[PREFIX+'ForcedStep'+str(s) for s in range(22,25)],body)

SOURCE.mkdir(parents=True,exist_ok=True)
records=[]
for module,text in FILES.items():
 path=SOURCE/(module+'.lean.txt')
 path.write_text(text)
 imports=re.findall(r'^import (\S+)$',text,re.M)
 names=re.findall(r'^#print axioms (\S+)$',text,re.M)
 records.append({'module':MOD+module,'path':'source/P196/W20ScalarT240/'+module+'.lean.txt','pin':pin(text),
                 'imports':imports,'printed_declarations':[NS+'.'+n for n in names],
                 'source_prints':names,'status':'SOURCE_ONLY_NOT_INVOKED'})
assert len(records)==73
by_module={r['module']:r for r in records}
seen=set();active=set();order=[]
def visit(m):
 if m in seen:return
 assert m not in active
 active.add(m)
 for dep in by_module[m]['imports']:
  if dep in by_module:visit(dep)
 active.remove(m);seen.add(m);order.append(m)
for m in by_module:visit(m)
counts={'sources':len(records),'finite_partitions':len(PARTITIONS),
        'new_unforced_one_rows':1971,'new_unforced_two_rows':22,
        'forced_one_rows':28,'forced_two_rows':538,
        'prints':sum(len(r['printed_declarations']) for r in records)}
index={'schema':'p196-preimage171-earlier-negative-finite-source-index-v1',
       'status':'SOURCE_ONLY_NOT_INVOKED','data':pin(DATA.read_bytes()),'source_generator':pin(Path(__file__).read_bytes()),
       'namespace':NS,'records':records,'build_order':order,'counts':counts,
       'qualifications':['No recurrence or feasibility routine was evaluated by this serializer.',
                         'Closed decide certificates remain uninvoked Lean source.',
                         'Every represented inward bit, source gate, partial edge, and target guard remains in the Lean implication.',
                         'Existing three-depth one/two forests retain their original source and native qualifications.']}
for name,obj in [('SOURCE_INDEX.json',index),('PARTITIONS.json',{'data':index['data'],'records':PARTITIONS}),('PUBLIC_STATEMENTS.json',{'namespace':NS,'records':PUBLIC})]:
 (OUT/name).write_text(json.dumps(obj,indent=2)+'\n')
print(json.dumps({'counts':counts,'source_index':pin((OUT/'SOURCE_INDEX.json').read_bytes()),
                  'partitions':pin((OUT/'PARTITIONS.json').read_bytes())},indent=2))

