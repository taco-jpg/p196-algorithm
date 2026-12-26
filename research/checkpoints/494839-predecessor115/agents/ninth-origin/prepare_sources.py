from pathlib import Path
import json,hashlib

ROOT=Path('/workspace/scratch/494839441414')
WORK=ROOT/'runtime_n12_x9_origin'
OUT=WORK/'src/P196/W20ScalarT240'
DATA=ROOT/'cp99_root/NEW_N12_PHASE22_DEPTH11_TO36_DATA.json'
raw=DATA.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='d47bebb00f2a3db8a91ecaa8622a8893e034afb28bd39ba385097f2ab4e0bc03'
saved=json.loads(raw)
labels={(6,0),(9,1),(10,0),(10,1),(14,1),(15,0)}
levels={s:sorted({tuple(q) for r in saved['records'] if r['phase']==s and (r['V'],r['K']) in labels for q in r['states']}) for s in range(22,32)}
assert all(q[6]!=9 for q in levels[31])
def pin(b):
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def seq(q):return '['+','.join(map(str,q))+']'
def tree(q):
 if not q:return '.empty'
 n=len(q)//2
 return '(.node '+tree(q[:n])+' '+seq(q[n])+' '+tree(q[n+1:])+')'
def write(name,text):
 p=OUT/(name+'.lean');p.parent.mkdir(parents=True,exist_ok=True)
 assert not p.exists(),str(p)
 p.write_text(text)
 return dict(module='P196.W20ScalarT240.'+name,path=str(p),**pin(text.encode()))
header='open PrefixTreeMembership PrefixWindow45 ExceptionalPrefix\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n'
name='Terminal22N12NonFiveTrees'
t='import P196.W20ScalarT240.PrefixTreeMembership\n\nnamespace W20ScalarT240.'+name+'\n'+header
t+='def nonFivePairs : List (Nat×Nat) := [(6,0),(9,1),(10,0),(10,1),(14,1),(15,0)]\n\n'
for s,qs in levels.items():
 t+=f'def tree{s} : PrefixTree := '+tree(qs)+'\n'+f'def at{s} : List (List Nat) := members tree{s}\n\n'
t+='def targetGuard (s : Nat) (q : List Nat) : Bool :=\n  if s=27 then decide (q.getD 6 0≠10) else true\n\nend W20ScalarT240.'+name+'\n'
records=[write(name,t)]
name='Terminal22N12NonFiveSeed'
t='import P196.W20ScalarT240.Terminal22N12NonFiveTrees\n\nnamespace W20ScalarT240.'+name+'\n'+header+'open Terminal22N12NonFiveTrees\n\n'
t+='theorem seedCover : ∀ V : Fin 19, ∀ K : Fin 2, ∀ B : Fin 19,\n    (V.val,K.val)∈nonFivePairs →\n    contains [18,11,6,13,16,15,9,7,5+(V.val+K.val)/10,\n      (V.val+1)%10+(V.val+K.val)%10,B.val] tree22=true := by\n  decide +kernel\n\n#print axioms seedCover\nend W20ScalarT240.'+name+'\n'
records.append(write(name,t))
for s in range(22,31):
 name=f'Terminal22N12NonFiveStep{s}'
 t='import P196.W20ScalarT240.Terminal22N12NonFiveTrees\n\nnamespace W20ScalarT240.'+name+'\n'+header+'open Terminal22N12NonFiveTrees\n\n'
 qs=levels[s];parts=[qs[i:i+8] for i in range(0,len(qs),8)]
 for i,part in enumerate(parts):
  t+=f'private def part{i} : List (List Nat) := '+'['+','.join(seq(q) for q in part)+']\n'
  t+=f'theorem piece{i} : ∀ c : Fin 2, part{i}.all (fun q => decide (\n    partialEdgeB {s} q ((partialRaw {s} q c.val).drop (advance {s})) c.val=true →\n    targetGuard {s+1} ((partialRaw {s} q c.val).drop (advance {s}))=true →\n    contains ((partialRaw {s} q c.val).drop (advance {s})) tree{s+1}=true))=true := by\n  decide +kernel\n#print axioms piece{i}\n\n'
 assoc=f'part{len(parts)-1}'
 for i in range(len(parts)-2,-1,-1):assoc=f'part{i} ++ ({assoc})'
 t+=f'theorem phase{s} : treeStepClaim {s} at{s} tree{s+1} (targetGuard {s+1}) := by\n  unfold treeStepClaim\n  intro c\n  have partition : at{s}={assoc} := by rfl\n  rw [partition]\n  repeat rw [List.all_append]\n  rw ['+', '.join(f'piece{i} c' for i in range(len(parts)))+'] <;> rfl\n\n'+f'#print axioms phase{s}\nend W20ScalarT240.'+name+'\n'
 records.append(write(name,t))
baseline=(ROOT/'cp99_root/src/P196/W20ScalarT240/Terminal20TwelveDeepPhase31Profile.lean').read_text()
start=baseline.index('theorem caps_phase22_good_eleven_phase31_mem')
stop=baseline.index('\ntheorem caps_phase20_low_twelve_deep_phase31_profile')
member=baseline[start:stop].replace('caps_phase22_good_eleven_phase31_mem','caps_phase22_nonfive_phase31_mem').replace('Terminal22N12GoodEleven','Terminal22N12NonFive').replace('goodPairs','nonFivePairs').replace('good_pair_bounds','nonfive_pair_bounds')
start=baseline.index('    (width : Nat)',stop)
stop=baseline.index(' :\n    (rows.getD (b+31)',start)
premises=baseline[start:stop]
name='Terminal20TwelveNinthOrigin'
t='\n'.join('import P196.W20ScalarT240.Terminal22N12NonFive'+suffix for suffix in ['Seed']+[f'Step{s}' for s in range(22,31)])+'\nimport P196.W20ScalarT240.Terminal20TwelvePhase36CarryBranches\n\n'
t+='namespace W20ScalarT240.'+name+'\nopen ExceptionalPrefix PrefixWindow45 JointChargeSupport PrefixTreeMembership\nopen Terminal20ThreeFiveFourteenLowCoreSupport Terminal22N12NonFiveTrees\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 100000\n\n'
t+='theorem nonfive_pair_bounds : nonFivePairs.all (fun p => decide (p.1≤18 ∧ p.2≤1))=true := by\n  decide +kernel\n\n'
t+='theorem phase31_no_nine : at31.all (fun q => decide (q.getD 6 0≠9))=true := by\n  decide +kernel\n\n'+member+'\n\n'
template=(WORK/'ACTUAL_WRAPPER_TEMPLATE.lean.txt').read_text()
assert template.count('@@PREMISES@@')==2
t+=template.replace('@@PREMISES@@',premises)
records.append(write(name,t))
projection=[]
for r in saved['records']:
 if r['phase']==31 and (r['V'],r['K']) in labels|{(5,1)}:
  projection.append({'label':[r['V'],r['K']],'states':len(r['states']),'seventh_values':sorted({q[6] for q in r['states']}),'ninth_value_count':sum(q[6]==9 for q in r['states'])})
origin={'schema':'p196-n12-ninth-origin-retained-label-projection-v1','source_data':dict(path=str(DATA),**pin(raw)),'labels':sorted(labels),'excluded_label':[5,1],'phase_counts':{s:len(qs) for s,qs in levels.items()},'phase31_seventh_values':sorted({q[6] for q in levels[31]}),'all_good_label_projection':projection,'transitions_evaluated_during_generation':0,'new_census_runs':0,'operation':'Exact saved per-label set unions and deterministic certificate source generation. No transition function called.','status':'SOURCE_PREPARED_UNCOMPILED','sources':records,'membership_wrapper_basis':pin(baseline.encode())}
WORK.mkdir(exist_ok=True)
(WORK/'SAVED_DATA_ORIGIN.json').write_text(json.dumps(origin,indent=2)+'\n')
(WORK/'SOURCE_PLAN.json').write_text(json.dumps({'schema':'p196-new-n12-ninth-origin-source-plan-v1','sources':records,'source_count':len(records),'native_bounds':{'wall_seconds':1200,'address_space_bytes':6*1024**3,'threads':1},'original_library':str(ROOT/'cp99_root/lib/lean'),'all_sources_new':True,'canonical_acceptance':False},indent=2)+'\n')
print(json.dumps({'source_count':len(records),'total_source_bytes':sum(r['bytes'] for r in records),'phase_counts':origin['phase_counts'],'phase31_seventh_values':origin['phase31_seventh_values'],'sources':records}))
