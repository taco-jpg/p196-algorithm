from pathlib import Path
import json
p=Path(__file__).resolve().parent;D=json.loads((p/'full-hybrid-data.json').read_text());ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
def head(imp):return f'import {imp}\nnamespace {ns}\nopen Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer\nopen NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 40000\n'
def end():return f'end {ns}\n'
def ar(x):return '#['+','.join(map(str,x))+']'
def block(x,fmt,pad,B=16):
 a=list(x)
 while len(a)%B:a.append(pad)
 return '[\n'+',\n'.join('['+','.join(fmt(z) for z in a[i:i+B])+']' for i in range(0,len(a),B))+'\n]'
def idxRow(x):return '['+','.join(f'({b},{i})' for b,i in x)+']'
def wit(w):k,j,e,c=w;return f'({k},{j},'+('none' if e is None else f'some {e}')+f',{c})'
def wrow(x):return '#['+','.join(map(wit,x))+']'
idxText=block(D['index'],idxRow,[]);limit=D['limit'];count=len(D['rankI'])
s=head('Head1PhysicalEligible').replace('import Head1PhysicalEligible\n','import Head1PhysicalEligible\nimport HybridMixedExact\nimport HybridFullExact\n')+f'''abbrev FullHybridLimit := {limit}
def fullRankIndexBlocks : List (List (List (Fin 29 × Nat))) := {idxText}
def fullIndividualBlocks : List (List (Array Nat)) := {block(D['rankI'],ar,[limit]*11)}
def fullGroupBlocks : List (List (Array Nat)) := {block(D['rankG'],ar,[limit]*11)}
def fullWitnessBlocks : List (List (Array (Nat × Nat × Option Nat × Nat))) := {block(D['witness'],wrow,[(0,0,None,0)]*11)}
def fullRankIndex (a : Fin 223) (b : Fin 29) : Nat := ((fastLookup 16 fullRankIndexBlocks a.val).find? (fun p => p.1==b)).map Prod.snd |>.getD {count}
def fullIR (x : FinalCell (223*29)) : Nat :=
  let (a,b) := unpack fullHead29.positive x.1
  let i := fullRankIndex a b
  if i<{count} then (fastLookup 16 fullIndividualBlocks i)[x.2.val]! else FullHybridLimit
def fullGR (x : FinalCell 223) : Nat := (fastLookup 16 fullGroupBlocks x.1.val)[x.2.val]!
def fullWit (x : FinalCell (223*29)) : Nat × Nat × Option Nat × Nat :=
  let (a,b) := unpack fullHead29.positive x.1
  let i := fullRankIndex a b
  if i<{count} then (fastLookup 16 fullWitnessBlocks i)[x.2.val]! else (0,0,none,0)
def fullWitMixedNode (x : FinalCell (223*29)) : Fin HybridMixedCount := ⟨(fullWit x).2.1%HybridMixedCount,Nat.mod_lt _ (by decide)⟩
def fullWitFullNode (x : FinalCell (223*29)) : Fin HybridFullCount := ⟨(fullWit x).2.1%HybridFullCount,Nat.mod_lt _ (by decide)⟩
def fullWitExtra (x : FinalCell (223*29)) := (fullWit x).2.2.1
def fullWitSlot (x : FinalCell (223*29)) : Fin 11 := ⟨(fullWit x).2.2.2%11,Nat.mod_lt _ (by decide)⟩
def fullWitRow (x : FinalCell (223*29)) : FinishRow := ⟨fullWitExtra x,(fullWitSlot x).val⟩
def fullMixedTarget (x : FinalCell (223*29)) : FinalCell 223 := (compact.run (hybridMixedNode (fullWitMixedNode x)).2.2 (fullWitExtra x).toList,fullWitSlot x)
def fullFullTarget (x : FinalCell (223*29)) : FinalCell (223*29) := (fullProfile.run (hybridFullNode (fullWitFullNode x)).2.2 (fullWitExtra x).toList,fullWitSlot x)
def fullFreeUnique (a : Fin 223) (b : Fin 29) (z : Fin 11) : Bool := (fullFiber a).all (fun b' => if FullEligible a b' z then decide (b'=b) else true)
def FullFreeEvidence (a : Fin 223) (b : Fin 29) (z : Fin 11) : Prop :=
  rankCell (a,z)<rankLimit ∧ allowed compact (a,z)=true ∧ fullFreeUnique a b z=true ∧ fullGR (witTarget (a,z))<fullIR (pack a b,z)
instance decFullFreeEvidence (a : Fin 223) (b : Fin 29) (z : Fin 11) : Decidable (FullFreeEvidence a b z) := inferInstanceAs (Decidable (rankCell (a,z)<rankLimit ∧ allowed compact (a,z)=true ∧ fullFreeUnique a b z=true ∧ fullGR (witTarget (a,z))<fullIR (pack a b,z)))
def FullMixedEvidence (x : FinalCell (223*29)) : Prop :=
  hybridMixedMarked (fullWitMixedNode x)=true ∧ (hybridMixedNode (fullWitMixedNode x)).2.1=x.1 ∧ fullWitRow x∈finishRows (hybridMixedNode (fullWitMixedNode x)).1.val x.2.val ∧ fullGR (fullMixedTarget x)<fullIR x
instance decFullMixedEvidence (x : FinalCell (223*29)) : Decidable (FullMixedEvidence x) := inferInstanceAs (Decidable (hybridMixedMarked (fullWitMixedNode x)=true ∧ (hybridMixedNode (fullWitMixedNode x)).2.1=x.1 ∧ fullWitRow x∈finishRows (hybridMixedNode (fullWitMixedNode x)).1.val x.2.val ∧ fullGR (fullMixedTarget x)<fullIR x))
def FullFullEvidence (x : FinalCell (223*29)) : Prop :=
  hybridFullMarked (fullWitFullNode x)=true ∧ (hybridFullNode (fullWitFullNode x)).2.1=x.1 ∧ fullWitRow x∈finishRows (hybridFullNode (fullWitFullNode x)).1.val x.2.val ∧ fullIR (fullFullTarget x)<fullIR x
instance decFullFullEvidence (x : FinalCell (223*29)) : Decidable (FullFullEvidence x) := inferInstanceAs (Decidable (hybridFullMarked (fullWitFullNode x)=true ∧ (hybridFullNode (fullWitFullNode x)).2.1=x.1 ∧ fullWitRow x∈finishRows (hybridFullNode (fullWitFullNode x)).1.val x.2.val ∧ fullIR (fullFullTarget x)<fullIR x))
def FullIndividualEvidence (a : Fin 223) (b : Fin 29) (z : Fin 11) : Prop :=
  ¬ FullEligible a b z ∨ (fullIR (pack a b,z)<FullHybridLimit ∧ (allowed fullProfile (pack a b,z)=false ∨
    if (fullWit (pack a b,z)).1=1 then FullFreeEvidence a b z else if (fullWit (pack a b,z)).1=2 then FullMixedEvidence (pack a b,z) else FullFullEvidence (pack a b,z)))
instance decFullIndividualEvidence (a : Fin 223) (b : Fin 29) (z : Fin 11) : Decidable (FullIndividualEvidence a b z) := inferInstanceAs (Decidable (¬ FullEligible a b z ∨ (fullIR (pack a b,z)<FullHybridLimit ∧ (allowed fullProfile (pack a b,z)=false ∨ if (fullWit (pack a b,z)).1=1 then FullFreeEvidence a b z else if (fullWit (pack a b,z)).1=2 then FullMixedEvidence (pack a b,z) else FullFullEvidence (pack a b,z)))))
def fullIndividualCheck (a : Fin 223) (z : Fin 11) : Bool := (fullFiber a).all (fun b => decide (FullIndividualEvidence a b z))
def fullGroupMembersCheck (a : Fin 223) (z : Fin 11) : Bool := (fullFiber a).all (fun b => if FullEligible a b z then decide (fullIR (pack a b,z)<fullGR (a,z)) else true)
def FullGroupEvidence (a : Fin 223) (z : Fin 11) : Prop := fullGR (a,z)<FullHybridLimit ∧ (allowed compact (a,z)=false ∨ fullGroupMembersCheck a z=true)
instance decFullGroupEvidence (a : Fin 223) (z : Fin 11) : Decidable (FullGroupEvidence a z) := inferInstanceAs (Decidable (fullGR (a,z)<FullHybridLimit ∧ (allowed compact (a,z)=false ∨ fullGroupMembersCheck a z=true)))
'''
# Separate giant finite literals into small provider modules: no proof or data change.
def cut(a,b):return s[s.index(a):s.index(b)]
idx=cut('abbrev FullHybridLimit','def fullIndividualBlocks')+cut('def fullRankIndex (','def fullIR (')
vals=cut('def fullIndividualBlocks','def fullWitnessBlocks')+cut('def fullIR (','def fullWit (')
wi=cut('def fullWitnessBlocks','def fullRankIndex (')+cut('def fullWit (','def fullWitMixedNode')
(p/'HybridProfileRankIndex.lean').write_text(head('Head1FiberData')+idx+end())
(p/'HybridProfileRankValues.lean').write_text(head('HybridProfileRankIndex')+vals+end())
# Large witness literal timed out in one compiler invocation; partition
# into 8-block pieces (each ≤128 source profile rows), preserving exact order.
witRows=list(D['witness'])
while len(witRows)%16:witRows.append([(0,0,None,0)]*11)
witParts=[];witNames=[]
for j in range(0,len(witRows),128):
 part=j//128+1;m=f'HybridProfileWitnessPart{part}';n=f'fullWitnessPart{part}'
 witParts.append(m);witNames.append(n)
 (p/(m+'.lean')).write_text(head('HybridProfileRankIndex')+f'def {n} : List (List (Array (Nat × Nat × Option Nat × Nat))) := '+block(witRows[j:j+128],wrow,[(0,0,None,0)]*11)+'\n'+end())
whead=head('HybridProfileRankIndex').replace('import HybridProfileRankIndex\n','import HybridProfileRankIndex\n'+''.join('import '+m+'\n' for m in witParts))
(p/'HybridProfileWitnessData.lean').write_text(whead+'def fullWitnessBlocks : List (List (Array (Nat × Nat × Option Nat × Nat))) := '+' ++ '.join(witNames)+'\n'+cut('def fullWit (','def fullWitMixedNode')+end())
prefix=head('Head1PhysicalEligible').replace('import Head1PhysicalEligible\n','import Head1PhysicalEligible\nimport HybridMixedExact\nimport HybridFullExact\nimport HybridProfileRankValues\nimport HybridProfileWitnessData\n')
(p/'HybridProfileRankData.lean').write_text(prefix+s[s.index('def fullWitMixedNode'):]+end());R=223;ck=4;batch=4;ss=[];parts=[]
for i in range(0,R,ck):
 k=min(ck,R-i);n=f'full_hybrid_rank_chunk{i}';parts.append(n);ss.append(f'theorem {n} : ∀ (a : Fin {k}) (z : Fin 11), let i : Fin 223 := ⟨a.val+{i},by have := a.isLt; omega⟩; fullIndividualCheck i z=true ∧ FullGroupEvidence i z := by decide +kernel\n#print axioms {n}\n')
mods=[]
for i in range(0,len(ss),batch):
 m=f'HybridProfileRankChecks{i//batch+1}';mods.append(m);(p/(m+'.lean')).write_text(head('HybridProfileRankData')+''.join(ss[i:i+batch])+end())
s=head(mods[0]).replace('import '+mods[0]+'\n',''.join('import '+m+'\n' for m in mods))+'theorem full_hybrid_rank_cert : ∀ (i : Fin 223) (z : Fin 11), fullIndividualCheck i z=true ∧ FullGroupEvidence i z := by\n  intro i z\n  have hbound := i.isLt\n'
for j,i in enumerate(range(0,R,ck)):
 k=min(ck,R-i);ind='  '+'  '*j
 if i+k<R:s+=f'{ind}by_cases hh{i} : i.val<{i+k}\n';ind+='  ';s+=ind[:-2]+'· '
 else:s+=ind
 s+=f'have hh : i.val-{i}<{k} := by omega\n{ind}have he : (⟨(i.val-{i})+{i},by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-{i}+{i}=i.val; omega)\n{ind}simpa only [he] using ({parts[j]} ⟨i.val-{i},hh⟩ z)\n'
 if i+k<R:s+=ind[:-2]+'·\n'
s+='#print axioms full_hybrid_rank_cert\n';(p/'HybridProfileRankExact.lean').write_text(s+end());(p/'full-hybrid-rank-modules.txt').write_text('\n'.join(['HybridProfileRankIndex','HybridProfileRankValues']+witParts+['HybridProfileWitnessData','HybridProfileRankData']+mods+['HybridProfileRankExact'])+'\n');print('rank modules',len(mods)+5+len(witParts))
