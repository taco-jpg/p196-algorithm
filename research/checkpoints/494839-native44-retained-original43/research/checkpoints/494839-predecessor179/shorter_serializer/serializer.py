"""Pure finite-source templates for the selected16 shorter-provider closure.
No transition, feasibility, incoming-image, proof, or native process is evaluated.
This module defines serialization functions only; importing it performs no work.
"""
import hashlib,json,re
PREFIX='Terminal22Selected16ShorterProviders'
MOD='P196.W20ScalarT240.'
NS='W20ScalarT240.'+PREFIX
EARLIER='Terminal22Preimage171Earlier'
THIRD='Terminal22PersistentThreeColumnFourCut'
PART=32
GROUP=8

def pin(raw):
 if isinstance(raw,str):raw=raw.encode()
 return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
def row(q):return '['+','.join(map(str,q))+']'
def rows(qs):return '['+','.join(row(q) for q in qs)+']'
def tree(qs):
 if not qs:return '.empty'
 k=len(qs)//2
 return '(.node '+tree(qs[:k])+' '+row(qs[k])+' '+tree(qs[k+1:])+')'
def chain(names):
 if not names:return '[]'
 v=names[-1]
 for n in reversed(names[:-1]):v='('+n+' ++ '+v+')'
 return v
def ordered(nodes):
 qs=sorted(n['row'] for n in nodes)
 assert len(qs)==len({tuple(q) for q in qs})
 return qs
def definition(name,typ,value):return 'def '+name+' : '+typ+' :=\n  '+value+'\n\n'
def theorem(name,typ,proof):
 return 'theorem '+name+' :\n    '+typ+' := by\n'+proof+'\n#print axioms '+name+'\n\n'
def header(imports):
 return ''.join('import '+MOD+i+'\n' for i in dict.fromkeys(imports))+'\nnamespace '+NS+'\nopen ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest\nopen PrefixTreeMixedDepth PrefixTreeThreeDepth ActualGuardedTripleForests\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n'
def emit(files,suffix,imports,body):
 name=PREFIX+suffix
 assert name not in files
 files[name]=header(imports)+body+'\nend '+NS+'\n'
 return name

def partition_groups(files,parts,s,tag,qs,claim,imports):
 groups=[]
 for start in range(0,len(qs),PART*GROUP):
  body='';names=[];proofs=[];group_index=start//(PART*GROUP)
  for off in range(start,min(len(qs),start+PART*GROUP),PART):
   idx=off//PART;nm=tag+'Rows'+str(s)+'_'+str(idx).zfill(4);th=tag+'Part'+str(s)+'_'+str(idx).zfill(4)
   values=qs[off:off+PART];names.append(nm);proofs.append(th)
   body+=definition(nm,'List (List Nat)',rows(values))
   body+=theorem(th,claim(nm),'  decide +kernel\n')
   parts.append({'phase':s,'tag':tag,'part':idx,'rows':values,'claim':claim(nm),'theorem':th})
  group_rows=tag+'GroupRows'+str(s)+'_'+str(group_index).zfill(3)
  group_step=tag+'GroupStep'+str(s)+'_'+str(group_index).zfill(3)
  body+=definition(group_rows,'List (List Nat)',chain(names))
  proof='  intro eta\n'
  if len(names)==1:proof+='  exact '+proofs[0]+' eta\n'
  else:proof+='  simp only ['+group_rows+',List.all_append,Bool.and_eq_true,and_assoc]\n  exact ⟨'+','.join(x+' eta' for x in proofs)+'⟩\n'
  body+=theorem(group_step,claim(group_rows),proof)
  module=emit(files,tag+'Group'+str(s)+'_'+str(group_index).zfill(3),imports,body)
  groups.append({'module':module,'rows':group_rows,'step':group_step})
 return groups

def aggregate(s,tag,fullsrc,claim,groups):
 pn=tag+'Partition'+str(s);sn=tag+'NewStep'+str(s)
 body=theorem(pn,fullsrc+' = '+chain([g['rows'] for g in groups]),'  '+('decide +kernel' if groups else 'rfl')+'\n')
 if not groups:proof='  intro eta\n  rfl\n'
 elif len(groups)==1:proof='  intro eta\n  rewrite ['+pn+']\n  exact '+groups[0]['step']+' eta\n'
 else:proof='  intro eta\n  rewrite ['+pn+']\n  simp only [List.all_append,Bool.and_eq_true,and_assoc]\n  exact ⟨'+','.join(g['step']+' eta' for g in groups)+'⟩\n'
 body+=theorem(sn,claim(fullsrc),proof)
 return body,sn

def build_unforced(data,guard_text):
 assert data['status']=='SAVED_NEGATIVE_DAG_EXTRACTED_ALL_LEAN_OBLIGATIONS_PENDING'
 assert data['final_phase']==53 and data['new_feasibility_queries']==0 and data['classification_mutations']==0
 assert sum(data['seed_counts'].values())==4238
 levels={n:{l['phase']:l for l in data[n+'_levels']} for n in ['one','two','three']}
 assert all(set(m)==set(range(22,54)) for m in levels.values())
 files={PREFIX+'Guards':guard_text};parts=[]
 for s in range(22,54):
  body=''
  for tag,name in [('a','one'),('b','two'),('c','three')]:
   body+=definition(tag+'Tree'+str(s),'PrefixTree',tree(ordered(levels[name][s]['nodes'])))
   body+=definition(tag+'At'+str(s),'List (List Nat)','members '+tag+'Tree'+str(s))
  body+=definition('oneTree'+str(s),'Forest','.join '+EARLIER+'.oneTree'+str(s)+' (.leaf aTree'+str(s)+')')
  body+=definition('twoTree'+str(s),'Forest','.join '+EARLIER+'.twoTree'+str(s)+' (.leaf bTree'+str(s)+')')
  body+=definition('threeTree'+str(s),'Forest','.join (.leaf '+THIRD+'.threeTree'+str(s)+') (.leaf cTree'+str(s)+')')
  for name in ['one','two','three']:body+=definition(name+'At'+str(s),'List (List Nat)','forestMembers '+name+'Tree'+str(s))
  emit(files,'Tree'+str(s),[PREFIX+'Guards',EARLIER+'Tree'+str(s)],body)
 for s in range(22,53):
  t=s+1
  ca=lambda src:'forestStepClaim '+str(s)+' '+src+' oneTree'+str(t)+' (oneGuard '+str(t)+')'
  cb=lambda src:'projectedForestStepClaim '+str(s)+' '+src+' oneTree'+str(t)+' twoTree'+str(t)+' (oneGuard '+str(t)+')'
  cc=lambda src:'guardedTripleForestStepClaim '+str(s)+' '+src+' oneTree'+str(t)+' twoTree'+str(t)+' threeTree'+str(t)+' (fun _ _ => true) (oneGuard '+str(t)+')'
  imports=[PREFIX+'Tree'+str(s),PREFIX+'Tree'+str(t)]
  groups={};body=''
  for tag,name,claim in [('a','one',ca),('b','two',cb),('c','three',cc)]:
   gs=partition_groups(files,parts,s,tag,ordered(levels[name][s]['nodes']),claim,imports);groups[tag]=gs
   code,_=aggregate(s,tag,tag+'At'+str(s),claim,gs);body+=code
  body+=unforced_old_steps(s,ca,cb,cc)
  emit(files,'Step'+str(s),imports+[EARLIER+'Step'+str(s),PREFIX+'Reuse']+[g['module'] for gs in groups.values() for g in gs],body)
 return files,parts

def unforced_old_steps(s,ca,cb,cc):
 t=s+1;body=''
 proof='  have prior : '+ca(EARLIER+'.oneAt'+str(s))+' := by\n'
 proof+='    change forestStepClaim '+str(s)+' '+EARLIER+'.oneAt'+str(s)+' (.join '+EARLIER+'.oneTree'+str(t)+' (.leaf aTree'+str(t)+')) ('+EARLIER+'.oneGuard '+str(t)+')\n'
 proof+='    exact PrefixTreeForest.extend_right '+str(s)+' '+EARLIER+'.oneAt'+str(s)+' '+EARLIER+'.oneTree'+str(t)+' (.leaf aTree'+str(t)+') ('+EARLIER+'.oneGuard '+str(t)+') '+EARLIER+'.oneStep'+str(s)+'\n'
 proof+='  change forestStepClaim '+str(s)+' ('+EARLIER+'.oneAt'+str(s)+' ++ aAt'+str(s)+') oneTree'+str(t)+' (oneGuard '+str(t)+')\n'
 proof+='  exact PrefixTreeForest.append_sources '+str(s)+' '+EARLIER+'.oneAt'+str(s)+' aAt'+str(s)+' oneTree'+str(t)+' (oneGuard '+str(t)+') prior aNewStep'+str(s)+'\n'
 body+=theorem('oneStep'+str(s),ca('oneAt'+str(s)),proof)
 proof='  have prior : '+cb(EARLIER+'.twoAt'+str(s))+' := by\n'
 proof+='    change projectedForestStepClaim '+str(s)+' '+EARLIER+'.twoAt'+str(s)+' (.join '+EARLIER+'.oneTree'+str(t)+' (.leaf aTree'+str(t)+')) (.join '+EARLIER+'.twoTree'+str(t)+' (.leaf bTree'+str(t)+')) ('+EARLIER+'.oneGuard '+str(t)+')\n'
 proof+='    exact extend_projected_forests '+str(s)+' '+EARLIER+'.twoAt'+str(s)+' '+EARLIER+'.oneTree'+str(t)+' '+EARLIER+'.twoTree'+str(t)+' (.leaf aTree'+str(t)+') (.leaf bTree'+str(t)+') ('+EARLIER+'.oneGuard '+str(t)+') '+EARLIER+'.twoStep'+str(s)+'\n'
 proof+='  change projectedForestStepClaim '+str(s)+' ('+EARLIER+'.twoAt'+str(s)+' ++ bAt'+str(s)+') oneTree'+str(t)+' twoTree'+str(t)+' (oneGuard '+str(t)+')\n'
 proof+='  exact append_projected_sources '+str(s)+' '+EARLIER+'.twoAt'+str(s)+' bAt'+str(s)+' oneTree'+str(t)+' twoTree'+str(t)+' (oneGuard '+str(t)+') prior bNewStep'+str(s)+'\n'
 body+=theorem('twoStep'+str(s),cb('twoAt'+str(s)),proof)
 q1=THIRD+'.oneTree'+str(t);q2=THIRD+'.twoTree'+str(t);q3=THIRD+'.threeTree'+str(t)
 source=THIRD+'.threeAt'+str(s);gate='(fun _ _ => true)';guard='(oneGuard '+str(t)+')'
 proof='  have prior : '+cc(source)+' := by\n'
 proof+='    have h0 := ActualGuardedTripleReuse.from_triple_tree_step '+str(s)+' '+source+' '+q1+' '+q2+' '+q3+' '+gate+' '+guard+' '+THIRD+'.threeStep'+str(s)+'\n'
 proof+='    apply monotone_guarded_three '+str(s)+' '+source+' '+q1+' '+q2+' (.leaf '+q3+') oneTree'+str(t)+' twoTree'+str(t)+' threeTree'+str(t)+' '+gate+' '+guard+' _ _ _ h0\n'
 proof+='    · intro q h\n      change ((forestContains q '+q1+' || forestContains q (.leaf '+EARLIER+'.aTree'+str(t)+')) || forestContains q (.leaf aTree'+str(t)+'))=true\n      simp only [h,Bool.true_or]\n'
 proof+='    · intro q h\n      change ((forestContains q '+q2+' || forestContains q (.leaf '+EARLIER+'.bTree'+str(t)+')) || forestContains q (.leaf bTree'+str(t)+'))=true\n      simp only [h,Bool.true_or]\n'
 proof+='    · intro q h\n      change (forestContains q (.leaf '+q3+') || forestContains q (.leaf cTree'+str(t)+'))=true\n      simp only [h,Bool.true_or]\n'
 proof+='  change guardedTripleForestStepClaim '+str(s)+' ('+source+' ++ cAt'+str(s)+') oneTree'+str(t)+' twoTree'+str(t)+' threeTree'+str(t)+' '+gate+' '+guard+'\n'
 proof+='  exact append_guarded_triple_sources '+str(s)+' '+source+' cAt'+str(s)+' oneTree'+str(t)+' twoTree'+str(t)+' threeTree'+str(t)+' '+gate+' '+guard+' prior cNewStep'+str(s)+'\n'
 body+=theorem('threeStep'+str(s),cc('threeAt'+str(s)),proof)
 return body

# These tables are copied from the exact retained ForcedTrees/ForcedStep sources.
# They are source-name inventories, not arithmetic feasibility classifications.
OLD_FORCED={'one':{22:{0,1},23:{0},24:{0}},
            'two':{22:{6,7},23:{3},24:{1}},
            'three':{22:set(),23:set(),24:set()}}
TAG={'one':'a','two':'b','three':'c'}
CAP={'one':'One','two':'Two','three':'Three'}

def old_has(name,s,code):
 return s in OLD_FORCED[name] and code in OLD_FORCED[name][s]
def earlier_base(name,s):
 return '(.leaf '+THIRD+'.threeTree'+str(s)+')' if name=='three' else EARLIER+'.'+name+'Tree'+str(s)
def old_base(name,s,code):
 if old_has(name,s,code):
  return EARLIER+'.forced'+CAP[name]+str(s)+'_'+str(code)+'Tree'
 return earlier_base(name,s)
def old_at(name,s,code):
 if old_has(name,s,code):
  return EARLIER+'.forced'+CAP[name]+str(s)+'_'+str(code)+'At'
 return (THIRD+'.threeAt' if name=='three' else EARLIER+'.'+name+'At')+str(s)
def forced_tree(name,s,code):
 if s>=25:return name+'Tree'+str(s)
 return 'forced'+CAP[name]+str(s)+'_'+str(code)+'Tree'
def forced_at(name,s,code):
 return 'forced'+CAP[name]+str(s)+'_'+str(code)+'At'
def forced_leaf(name,s,code):
 return 'f'+TAG[name]+'Tree'+str(s)+'_'+str(code)
def forced_rows(name,s,code):
 return 'f'+TAG[name]+'At'+str(s)+'_'+str(code)
def bf(f):return 'forestContains q '+f
def disj(a,b):return '('+a+' || '+b+')'
def target_bool(name,s,code,expand_earlier=False):
 if name=='three':base=bf('(.leaf '+THIRD+'.threeTree'+str(s)+')')
 elif expand_earlier:
  base=disj(bf(THIRD+'.'+name+'Tree'+str(s)),bf('(.leaf '+EARLIER+'.'+TAG[name]+'Tree'+str(s)+')'))
 else:base=bf(EARLIER+'.'+name+'Tree'+str(s))
 if old_has(name,s,code):
  base=disj(base,bf('(.leaf '+EARLIER+'.f'+CAP[name]+str(s)+'_'+str(code)+'Tree)'))
 extra=bf('(.leaf '+TAG[name]+'Tree'+str(s)+')')
 if s<25:extra=disj(extra,bf('(.leaf '+forced_leaf(name,s,code)+')'))
 return disj(base,extra)

def include_old_base(name,s,code):
 base=old_base(name,s,code)
 extra=bf('(.leaf '+TAG[name]+'Tree'+str(s)+')')
 if s<25:extra=disj(extra,bf('(.leaf '+forced_leaf(name,s,code)+')'))
 return 'intro q h\nchange '+disj(bf(base),extra)+'=true\nsimp only [h,Bool.true_or]\n'

def include_earlier(name,s,code,from_old_third=False):
 return 'intro q h\nchange '+target_bool(name,s,code,from_old_third)+'=true\nsimp only [h,Bool.true_or]\n'

def include_unforced(name,s,code):
 if s>=25:return 'intro q h\nexact h\n'
 base=earlier_base(name,s)
 newleaf='(.leaf '+TAG[name]+'Tree'+str(s)+')'
 return ('intro q h\nchange '+disj(bf(base),bf(newleaf))+'=true at h\n'+
  'change '+target_bool(name,s,code)+'=true\n'+
  'cases hOld : '+bf(base)+' with\n'+
  '| true => simp only [hOld,Bool.true_or]\n'+
  '| false =>\n'+
  '    have hNew : '+bf(newleaf)+'=true := by\n'+
  '      simpa only [hOld,Bool.false_or] using h\n'+
  '    simp only [hNew,Bool.true_or,Bool.or_true]\n')

def indent(text,n):
 return ''.join(' '*n+line+'\n' for line in text.rstrip('\n').split('\n'))

def forced_claim(s,code,name,src):
 t=s+1;d=code//2;args=' '.join(forced_tree(n,t,d) for n in ['one','two','three'][:['one','two','three'].index(name)+1])
 return 'forced'+CAP[name]+'StepClaim '+str(s)+' '+str(code%2)+' '+src+' '+args

def forced_prior_proof(s,code,name):
 t=s+1;d=code//2;req=str(code%2);source=old_at(name,s,code)
 new=[forced_tree(n,t,d) for n in ['one','two','three']]
 old=[old_base(n,t,d) for n in ['one','two','three']]
 if name=='one':
  if old_has(name,s,code):h=EARLIER+'.forcedOne'+str(s)+'_'+str(code)+'Step'
  else:
   old[0]=earlier_base('one',t)
   h='(unforced_one_with_gate '+str(s)+' '+req+' '+source+' '+old[0]+' '+EARLIER+'.oneStep'+str(s)+')'
  text='apply monotone_forced_one '+str(s)+' '+req+' '+source+' '+old[0]+' '+new[0]+' _ '+h+'\n'
  proof=include_old_base('one',t,d) if old_has(name,s,code) else include_earlier('one',t,d)
  return text+proof
 if name=='two':
  if old_has(name,s,code):h=EARLIER+'.forcedTwo'+str(s)+'_'+str(code)+'Step'
  else:
   old=[earlier_base('one',t),earlier_base('two',t),old[2]]
   h='(unforced_two_with_gate '+str(s)+' '+req+' '+source+' '+old[0]+' '+old[1]+' '+EARLIER+'.twoStep'+str(s)+')'
  text='apply monotone_forced_two '+str(s)+' '+req+' '+source+' '+old[0]+' '+old[1]+' '+new[0]+' '+new[1]+' _ _ '+h+'\n'
  for n in ['one','two']:
   p=include_old_base(n,t,d) if old_has(name,s,code) else include_earlier(n,t,d)
   text+='· '+p.split('\n',1)[0]+'\n'+indent(p.split('\n',1)[1],2)
  return text
 old=[THIRD+'.oneTree'+str(t),THIRD+'.twoTree'+str(t),'(.leaf '+THIRD+'.threeTree'+str(t)+')']
 gate='(gateThree '+req+')';guard='(oneGuard '+str(t)+')'
 text='have h0 := ActualGuardedTripleReuse.from_triple_tree_step '+str(s)+' '+source+' '+old[0]+' '+old[1]+' '+THIRD+'.threeTree'+str(t)+' '+gate+' '+guard+' '+THIRD+'.threeStep'+str(s)+'\n'
 text+='apply monotone_guarded_three '+str(s)+' '+source+' '+' '.join(old+new)+' '+gate+' '+guard+' _ _ _ h0\n'
 for n in ['one','two','three']:
  p=include_earlier(n,t,d,n!='three')
  text+='· '+p.split('\n',1)[0]+'\n'+indent(p.split('\n',1)[1],2)
 return text

def forced_unforced_proof(s,code,name):
 t=s+1;d=code//2;req=str(code%2);tag=TAG[name];source=tag+'At'+str(s)
 old=[n+'Tree'+str(t) for n in ['one','two','three']]
 new=[forced_tree(n,t,d) for n in ['one','two','three']]
 if name=='one':
  h='(unforced_one_with_gate '+str(s)+' '+req+' '+source+' '+old[0]+' aNewStep'+str(s)+')'
  return 'apply monotone_forced_one '+str(s)+' '+req+' '+source+' '+old[0]+' '+new[0]+' _ '+h+'\n'+include_unforced(name,t,d)
 if name=='two':
  h='(unforced_two_with_gate '+str(s)+' '+req+' '+source+' '+old[0]+' '+old[1]+' bNewStep'+str(s)+')'
  text='apply monotone_forced_two '+str(s)+' '+req+' '+source+' '+old[0]+' '+old[1]+' '+new[0]+' '+new[1]+' _ _ '+h+'\n'
  for n in ['one','two']:
   p=include_unforced(n,t,d)
   text+='· '+p.split('\n',1)[0]+'\n'+indent(p.split('\n',1)[1],2)
  return text
 gate='(gateThree '+req+')';guard='(oneGuard '+str(t)+')'
 text='have h0 := ActualGuardedTripleReuse.restrict_gate '+str(s)+' '+source+' '+' '.join(old)+' (fun _ _ => true) '+gate+' '+guard+' (by intro q eta h; rfl) cNewStep'+str(s)+'\n'
 text+='apply monotone_guarded_three '+str(s)+' '+source+' '+' '.join(old+new)+' '+gate+' '+guard+' _ _ _ h0\n'
 for n in ['one','two','three']:
  p=include_unforced(n,t,d)
  text+='· '+p.split('\n',1)[0]+'\n'+indent(p.split('\n',1)[1],2)
 return text

def forced_assembly(s,code,name,newstep):
 source=old_at(name,s,code);tag=TAG[name];middle=tag+'At'+str(s);last=forced_rows(name,s,code)
 allsrc=forced_at(name,s,code);t=s+1;d=code//2;req=str(code%2)
 claim=lambda xs:forced_claim(s,code,name,xs)
 proof='  have prior : '+claim(source)+' := by\n'+indent(forced_prior_proof(s,code,name),4)
 proof+='  have unforced : '+claim(middle)+' := by\n'+indent(forced_unforced_proof(s,code,name),4)
 proof+='  change '+claim('('+source+' ++ ('+middle+' ++ '+last+'))')+'\n'
 if name=='three':
  targets=' '.join(forced_tree(n,t,d) for n in ['one','two','three'])
  common=targets+' (gateThree '+req+') (oneGuard '+str(t)+')'
  proof+='  exact append_guarded_triple_sources '+str(s)+' '+source+' ('+middle+' ++ '+last+') '+common+' prior\n'
  proof+='    (append_guarded_triple_sources '+str(s)+' '+middle+' '+last+' '+common+' unforced '+newstep+')\n'
 else:
  targets=' '.join(forced_tree(n,t,d) for n in ['one','two'][:1 if name=='one' else 2])
  helper='append_forced_'+name
  proof+='  exact '+helper+' '+str(s)+' '+req+' '+source+' ('+middle+' ++ '+last+') '+targets+' prior\n'
  proof+='    ('+helper+' '+str(s)+' '+req+' '+middle+' '+last+' '+targets+' unforced '+newstep+')\n'
 return theorem('forced'+CAP[name]+str(s)+'_'+str(code)+'Step',claim(allsrc),proof)

def build_forced(data,files,parts,reuse_text):
 assert PREFIX+'Reuse' not in files
 files[PREFIX+'Reuse']=reuse_text
 lev={n:{l['phase']:l for l in data['forced_'+n+'_levels']} for n in ['one','two','three']}
 assert all(set(v)=={22,23,24} for v in lev.values())
 for s in range(22,25):
  body=''
  for code in range(2**(25-s)):
   for name in ['one','two','three']:
    ns=[n for n in lev[name][s]['nodes'] if n['remaining_code']==code]
    assert all(n['required_carry']==code%2 for n in ns)
    body+=definition(forced_leaf(name,s,code),'PrefixTree',tree(ordered(ns)))
    body+=definition(forced_rows(name,s,code),'List (List Nat)','members '+forced_leaf(name,s,code))
    value='.join '+old_base(name,s,code)+' (.join (.leaf '+TAG[name]+'Tree'+str(s)+') (.leaf '+forced_leaf(name,s,code)+'))'
    body+=definition(forced_tree(name,s,code),'Forest',value)
    body+=definition(forced_at(name,s,code),'List (List Nat)','forestMembers '+forced_tree(name,s,code))
  emit(files,'ForcedTrees'+str(s),[PREFIX+'Tree'+str(s),EARLIER+'ForcedTrees'+str(s)],body)
 for s in range(22,25):
  imports=[PREFIX+'ForcedTrees'+str(s),PREFIX+'Step'+str(s),PREFIX+'Reuse',EARLIER+'ForcedStep'+str(s)]
  if s<24:imports.append(PREFIX+'ForcedTrees'+str(s+1))
  body='';groupmods=[]
  for code in range(2**(25-s)):
   for name in ['one','two','three']:
    ns=[n for n in lev[name][s]['nodes'] if n['remaining_code']==code]
    tag='f'+CAP[name]+'Code'+str(code)
    claim=lambda xs,name=name,code=code:forced_claim(s,code,name,xs)
    gs=partition_groups(files,parts,s,tag,ordered(ns),claim,imports)
    groupmods.extend(g['module'] for g in gs)
    snippet,newstep=aggregate(s,tag,forced_rows(name,s,code),claim,gs)
    body+=snippet+forced_assembly(s,code,name,newstep)
  emit(files,'ForcedStep'+str(s),imports+groupmods,body)
 return files,parts

def cover_expr(name,s,code,q='q'):
 trees=[forced_tree(n,s,code) if code is not None else n+'Tree'+str(s) for n in ['one','two','three']]
 if name=='one':return 'forestContains '+q+' '+trees[0]
 if name=='two':return '(forestContains (trimLast '+q+') '+trees[0]+' || forestContains '+q+' '+trees[1]+')'
 return '(forestContains (trimLast (trimLast '+q+')) '+trees[0]+' || (forestContains (trimLast '+q+') '+trees[1]+' || forestContains '+q+' '+trees[2]+'))'

def request_prefix(name,s,code):
 return 'request'+CAP[name]+str(s)+('' if code is None else '_'+str(code))
def cover_claim(name,s,code,src):
 return src+'.all (fun q => '+cover_expr(name,s,code)+')=true'

def membership_groups(files,parts,name,s,code,qs,imports):
 stem=request_prefix(name,s,code);groups=[]
 for start in range(0,len(qs),PART*GROUP):
  body='';names=[];proofs=[];group_index=start//(PART*GROUP)
  for off in range(start,min(len(qs),start+PART*GROUP),PART):
   idx=off//PART;nm=stem+'Rows'+str(idx).zfill(4);th=stem+'Part'+str(idx).zfill(4)
   values=qs[off:off+PART];names.append(nm);proofs.append(th)
   body+=definition(nm,'List (List Nat)',rows(values))
   body+=theorem(th,cover_claim(name,s,code,nm),'  decide +kernel\n')
   parts.append({'kind':'requested_prefix_membership','phase':s,'layer':name,'code':code,'part':idx,'rows':values,'claim':cover_claim(name,s,code,nm),'theorem':th})
  gr=stem+'GroupRows'+str(group_index).zfill(3);gt=stem+'GroupStep'+str(group_index).zfill(3)
  body+=definition(gr,'List (List Nat)',chain(names))
  if len(names)==1:proof='  exact '+proofs[0]+'\n'
  else:proof='  simp only ['+gr+',List.all_append,Bool.and_eq_true,and_assoc]\n  exact ⟨'+','.join(proofs)+'⟩\n'
  body+=theorem(gt,cover_claim(name,s,code,gr),proof)
  mod=emit(files,'Request'+CAP[name]+str(s)+('U' if code is None else 'Code'+str(code))+'Group'+str(group_index).zfill(3),imports,body)
  groups.append({'module':mod,'rows':gr,'step':gt})
 return groups

def build_requests(data,files,parts):
 buckets={}
 for x in data['initial']:
  name=['one','two','three'][x['layer']-1]
  key=(name,x['phase'],x['remaining_code'])
  buckets.setdefault(key,{})[tuple(x['row'])]=x
 assert sum(len(b) for b in buckets.values())<=4238
 for s in range(22,54):
  body=''
  choices=[(n,None) for n in ['one','two','three']]
  if s<25:choices +=[(n,c) for c in range(2**(25-s)) for n in ['one','two','three']]
  for name,code in choices:
   qs=[list(q) for q in sorted(buckets.get((name,s,code),{}))]
   stem=request_prefix(name,s,code)
   body+=definition(stem+'Tree','PrefixTree',tree(qs))
   body+=definition(stem+'At','List (List Nat)','members '+stem+'Tree')
  imports=[PREFIX+'Tree'+str(s)]
  if s<25:imports.append(PREFIX+'ForcedTrees'+str(s))
  emit(files,'RequestTrees'+str(s),imports,body)
  body='';mods=[]
  for name,code in choices:
   qs=[list(q) for q in sorted(buckets.get((name,s,code),{}))]
   stem=request_prefix(name,s,code);full=stem+'At';pn=stem+'Partition';sn=stem+'Cover'
   gs=membership_groups(files,parts,name,s,code,qs,[PREFIX+'RequestTrees'+str(s)])
   mods.extend(g['module'] for g in gs)
   body+=theorem(pn,full+' = '+chain([g['rows'] for g in gs]),'  '+('decide +kernel' if gs else 'rfl')+'\n')
   if not gs:proof='  rfl\n'
   elif len(gs)==1:proof='  rewrite ['+pn+']\n  exact '+gs[0]['step']+'\n'
   else:proof='  rewrite ['+pn+']\n  simp only [List.all_append,Bool.and_eq_true,and_assoc]\n  exact ⟨'+','.join(g['step'] for g in gs)+'⟩\n'
   body+=theorem(sn,cover_claim(name,s,code,full),proof)
  emit(files,'RequestCover'+str(s),[PREFIX+'RequestTrees'+str(s)]+mods,body)
 return files,parts

def request_target_bindings(data):
 levels={i+1:{l['phase']:l for l in data[n+'_levels']} for i,n in enumerate(['one','two','three'])}
 forced={i+1:{l['phase']:l for l in data['forced_'+n+'_levels']} for i,n in enumerate(['one','two','three'])}
 prior={(r['layer'],r['phase'],r['old_index'],tuple(r['extras'])):r for r in data['used_prior']}
 prior_forced={(r['layer'],r['phase'],r['old_index'],tuple(r['extras']),r['remaining_code']):r for r in data['used_prior_forced']}
 out=[]
 for ordinal,x in enumerate(data['initial']):
  ref=x['target'];kind=ref['kind'];layer=int(kind.rsplit('_',1)[1]);s=ref['phase']
  if kind.startswith('new_'):r=levels[layer][s]['nodes'][ref['node']]
  elif kind.startswith('forced_'):r=forced[layer][s]['nodes'][ref['node']]
  elif kind.startswith('prior_forced_'):r=prior_forced[(layer,s,ref['old_index'],tuple(ref['extras']),ref['remaining_code'])]
  elif kind.startswith('prior_'):r=prior[(layer,s,ref['old_index'],tuple(ref['extras']))]
  else:raise AssertionError('unknown retained reference')
  assert s==x['phase'] and layer<=x['layer']
  assert x['row'][:len(r['row'])]==r['row']
  if 'remaining_code' in r:assert r['remaining_code']==x['remaining_code']
  name=['one','two','three'][x['layer']-1]
  out.append({'ordinal':ordinal,'request_id':x['id'],'label':x['label'],'phase':s,'source_layer':x['layer'],'row':x['row'],'remaining_code':x['remaining_code'],'exact_target':ref,'target_layer':layer,'target_row':r['row'],'same_prefix_projection':True,'requests':x['requests'],'finite_cover':NS+'.'+request_prefix(name,s,x['remaining_code'])+'Cover','source_only':True})
 assert len(out)==4238 and sum(len(x['requests']) for x in out)==37097
 return out
