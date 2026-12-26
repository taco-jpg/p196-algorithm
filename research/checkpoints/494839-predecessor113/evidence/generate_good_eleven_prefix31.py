from pathlib import Path
import json,hashlib
w=Path('/workspace/scratch/494839441414/cp99_root'); out=w/'src/P196/W20ScalarT240'
data=w/'NEW_N12_PHASE22_DEPTH11_TO36_DATA.json'; raw=data.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='d47bebb00f2a3db8a91ecaa8622a8893e034afb28bd39ba385097f2ab4e0bc03'
d=json.loads(raw); good={(5,1),(6,0),(9,1),(10,0),(10,1),(14,1),(15,0)}
levels={s:sorted({tuple(q) for r in d['records'] if r['phase']==s and (r['V'],r['K']) in good for q in r['states']}) for s in range(22,32)}
def seq(q):return '['+','.join(map(str,q))+']'
def tree(q):
 if not q:return '.empty'
 n=len(q)//2
 return '(.node '+tree(q[:n])+' '+seq(q[n])+' '+tree(q[n+1:])+')'
header='open PrefixTreeMembership\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n'
name='Terminal22N12GoodElevenTrees'
t='import P196.W20ScalarT240.PrefixTreeMembership\n\nnamespace W20ScalarT240.'+name+'\n'+header
t+='def goodPairs : List (Nat×Nat) := [(5,1),(6,0),(9,1),(10,0),(10,1),(14,1),(15,0)]\n\n'
for s,qs in levels.items():
 t+=f'def tree{s} : PrefixTree := '+tree(qs)+'\n'+f'def at{s} : List (List Nat) := members tree{s}\n\n'
t+='def targetGuard (s : Nat) (q : List Nat) : Bool :=\n  if s=27 then decide (q.getD 6 0≠10) else true\n\nend W20ScalarT240.'+name+'\n'
assert not (out/(name+'.lean')).exists();(out/(name+'.lean')).write_text(t)
name='Terminal22N12GoodElevenSeed'
t='import P196.W20ScalarT240.Terminal22N12GoodElevenTrees\n\nnamespace W20ScalarT240.'+name+'\n'+header+'open Terminal22N12GoodElevenTrees\n\n'
t+='theorem seedCover : ∀ V : Fin 19, ∀ K : Fin 2, ∀ B : Fin 19,\n    (V.val,K.val)∈goodPairs →\n    contains [18,11,6,13,16,15,9,7,5+(V.val+K.val)/10,\n      (V.val+1)%10+(V.val+K.val)%10,B.val] tree22=true := by\n  decide +kernel\n\n#print axioms seedCover\nend W20ScalarT240.'+name+'\n'
assert not (out/(name+'.lean')).exists();(out/(name+'.lean')).write_text(t)
for s in range(22,31):
 name=f'Terminal22N12GoodElevenStep{s}'
 t='import P196.W20ScalarT240.Terminal22N12GoodElevenTrees\n\nnamespace W20ScalarT240.'+name+'\n'+header+'open Terminal22N12GoodElevenTrees\n\n'
 qs=levels[s]; parts=[qs[i:i+8] for i in range(0,len(qs),8)]
 for i,part in enumerate(parts):
  t+=f'private def part{i} : List (List Nat) := '+ '['+','.join(seq(q) for q in part)+']\n'
  t+=f'theorem piece{i} : ∀ c : Fin 2, part{i}.all (fun q => decide (\n    partialEdgeB {s} q ((partialRaw {s} q c.val).drop (advance {s})) c.val=true →\n    targetGuard {s+1} ((partialRaw {s} q c.val).drop (advance {s}))=true →\n    contains ((partialRaw {s} q c.val).drop (advance {s})) tree{s+1}=true))=true := by\n  decide +kernel\n#print axioms piece{i}\n\n'
 assoc=f'part{len(parts)-1}'
 for i in range(len(parts)-2,-1,-1):assoc=f'part{i} ++ ({assoc})'
 t+=f'theorem phase{s} : treeStepClaim {s} at{s} tree{s+1} (targetGuard {s+1}) := by\n  unfold treeStepClaim\n  intro c\n  have partition : at{s}={assoc} := by rfl\n  rw [partition]\n  repeat rw [List.all_append]\n  rw ['+', '.join(f'piece{i} c' for i in range(len(parts)))+'] <;> rfl\n\n'+f'#print axioms phase{s}\nend W20ScalarT240.'+name+'\n'
 assert not (out/(name+'.lean')).exists();(out/(name+'.lean')).write_text(t)
origin={'schema':'P196_GOOD_LABEL_PREFIX31_SAVED_DATA_V1','input_git':'b3d79027878579e80206e3d818207527cd3748eb','input_sha256':hashlib.sha256(raw).hexdigest(),'pairs':sorted(good),'phase_counts':{str(s):len(q) for s,q in levels.items()},'conditional_phase31_seventh_if_sixth_one':sorted({q[6] for q in levels[31] if q[5]==1}),'transitions_executed':0,'operation':'Exact set unions of retained original per-label records; balanced-tree representation and proof certificate source only. No reachability probe rerun.','source_status':'UNCOMPILED_AT_GENERATION'}
(w/'N12_GOOD_ELEVEN_PHASE31_ORIGIN.json').write_text(json.dumps(origin,indent=2)+'\n')
runner=w/'run_new_module_diagnostic.py';r=runner.read_text(); names=['Terminal22N12GoodElevenTrees','Terminal22N12GoodElevenSeed']+[f'Terminal22N12GoodElevenStep{s}' for s in range(22,31)]
r=r.replace('if name not in (','if name not in ('+','.join(json.dumps(n) for n in names)+',',1);runner.write_text(r)
print(json.dumps({'source_files':len(names),'source_bytes':sum((out/(n+'.lean')).stat().st_size for n in names),'counts':origin['phase_counts']}))
