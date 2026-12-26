from pathlib import Path
import json,hashlib
w=Path('/workspace/scratch/494839441414/cp99_root');out=w/'src/P196/W20ScalarT240'
p=w/'NEW_N12_PHASE22_DEPTH11_TO36_DATA.json';raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()=='d47bebb00f2a3db8a91ecaa8622a8893e034afb28bd39ba385097f2ab4e0bc03'
d=json.loads(raw);good={(5,1),(6,0),(9,1),(10,0),(10,1),(14,1),(15,0)}
prefix={32:[18,1,2,0,7,3],33:[10,3,2,7,10],34:[1,7,4,15,1],35:[6,8,11,10,7]}
levels={s:sorted({tuple(q) for r in d['records'] if r['phase']==s and (r['V'],r['K']) in good for q in r['states'] if s not in prefix or q[:len(prefix[s])]==prefix[s]}) for s in range(31,37)}
def seq(q):return '['+','.join(map(str,q))+']'
def tree(q):
 if not q:return '.empty'
 n=len(q)//2
 return '(.node '+tree(q[:n])+' '+seq(q[n])+' '+tree(q[n+1:])+')'
header='open PrefixTreeMembership PrefixWindow45 ExceptionalPrefix\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 12000000\nset_option maxRecDepth 100000\n\n'
name='Terminal31N12GoodLateTrees';t='import P196.W20ScalarT240.Terminal22N12GoodElevenTrees\n\nnamespace W20ScalarT240.'+name+'\n'+header
for s in range(32,37):t+=f'def tree{s} : PrefixTree := '+tree(levels[s])+'\n'+f'def at{s} : List (List Nat) := members tree{s}\n\n'
t+='def targetGuard (s : Nat) (q : List Nat) : Bool :=\n'
for s,pre in prefix.items():t+=f'  if s={s} then decide (q.take {len(pre)}={seq(pre)}) else\n'
t+='  if s=36 then decide (q.getD 4 0=15) else true\n\nend W20ScalarT240.'+name+'\n'
assert not (out/(name+'.lean')).exists();(out/(name+'.lean')).write_text(t)
for s in range(31,36):
 name=f'Terminal31N12GoodLateStep{s}'
 t='import P196.W20ScalarT240.Terminal31N12GoodLateTrees\n\nnamespace W20ScalarT240.'+name+'\n'+header+'open Terminal31N12GoodLateTrees\n'
 if s==31:t+='open Terminal22N12GoodElevenTrees in\n'
 # Only the source identifier is qualified for phase31; all late targets stay in the late namespace.
 if s==31:t=t.removesuffix('open Terminal22N12GoodElevenTrees in\n')
 t+='\n';qs=levels[s];parts=[qs[i:i+8] for i in range(0,len(qs),8)]
 for i,part in enumerate(parts):
  t+=f'private def part{i} : List (List Nat) := ['+','.join(seq(q) for q in part)+']\n'
  t+=f'theorem piece{i} : ∀ c : Fin 2, part{i}.all (fun q => decide (\n    partialEdgeB {s} q ((partialRaw {s} q c.val).drop (advance {s})) c.val=true →\n    targetGuard {s+1} ((partialRaw {s} q c.val).drop (advance {s}))=true →\n    contains ((partialRaw {s} q c.val).drop (advance {s})) tree{s+1}=true))=true := by\n  decide +kernel\n#print axioms piece{i}\n\n'
 assoc=f'part{len(parts)-1}'
 for i in range(len(parts)-2,-1,-1):assoc=f'part{i} ++ ({assoc})'
 src=f'Terminal22N12GoodElevenTrees.at31' if s==31 else f'at{s}'
 t+=f'theorem phase{s} : treeStepClaim {s} {src} tree{s+1} (targetGuard {s+1}) := by\n  unfold treeStepClaim\n  intro c\n  have partition : {src}={assoc} := by rfl\n  rw [partition]\n  repeat rw [List.all_append]\n  rw ['+', '.join(f'piece{i} c' for i in range(len(parts)))+'] <;> rfl\n\n'+f'#print axioms phase{s}\nend W20ScalarT240.'+name+'\n'
 assert not (out/(name+'.lean')).exists();(out/(name+'.lean')).write_text(t)
origin={'schema':'P196_N12_LATE_SAVED_PREFIX_FILTER_V1','input_sha256':hashlib.sha256(raw).hexdigest(),'input_git':'b3d79027878579e80206e3d818207527cd3748eb','pairs':sorted(good),'counts':{str(s):len(q) for s,q in levels.items()},'guards':prefix,'final_guard':'Q36[4]=15','new_transitions':0,'claimed_actual_endpoint':'pending finite certificates and same-row guard suppliers'}
(w/'N12_GOOD_LATE_PHASE36_ORIGIN.json').write_text(json.dumps(origin,indent=2)+'\n')
runner=w/'run_new_module_diagnostic.py';r=runner.read_text();names=['Terminal31N12GoodLateTrees']+[f'Terminal31N12GoodLateStep{s}' for s in range(31,36)];r=r.replace('if name not in (','if name not in ('+','.join(json.dumps(n) for n in names)+',',1);runner.write_text(r)
print(json.dumps({'files':len(names),'counts':origin['counts']}))
