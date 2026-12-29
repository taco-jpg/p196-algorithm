"""Generate group-only rank and terminal witness checks for exact center2 profile.
Single two-hop source has an explicit separately checked full+mixed witness.
"""
from pathlib import Path
import json
p=Path(__file__).resolve().parent;D=json.loads((p/'center2-cofinal-rank-data.json').read_text());ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
def header(ims):return ''.join('import '+m+'\n' for m in ims)+f'namespace {ns}\nopen Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer\nopen NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 40000\n'
def write(n,s):(p/(n+'.lean')).write_text(s+f'end {ns}\n')
def ar(x):return '#['+','.join(map(str,x))+']'
def block(x,fmt,pad,B=16):
 a=list(x)
 while len(a)%B:a.append(pad)
 return '[\n'+',\n'.join('['+','.join(fmt(z) for z in a[i:i+B])+']' for i in range(0,len(a),B))+'\n]'
def idxrow(x):return '['+','.join(f'({b},{i})' for b,i in x)+']'
def wit(w):k,j,e,c=w;return f'({k},{j},'+('none' if e is None else f'some {e}')+f',{c})'
def wrow(x):return '#['+','.join(map(wit,x))+']'
lim=D['limit'];count=len(D['witness']);mods=['Center2GroupRankIndex']
write(mods[0],header(['Center2FiberData'])+f'''abbrev Center2GroupLimit := {lim}
def center2RankIndexBlocks : List (List (List (Fin 145 × Nat))) := {block(D['index'],idxrow,[])}
def center2RankIndex (a : Fin 223) (b : Fin 145) : Nat := ((fastLookup 16 center2RankIndexBlocks a.val).find? (fun p => p.1==b)).map Prod.snd |>.getD {count}
''')
mods+=['Center2GroupRankValues'];write(mods[-1],header(['Center2GroupRankIndex'])+f'''def center2GroupBlocks : List (List (Array Nat)) := {block(D['rankG'],ar,[lim]*11)}
def center2GR (x : FinalCell 223) : Nat := (fastLookup 16 center2GroupBlocks x.1.val)[x.2.val]!
''')
w=list(D['witness']);pad=[(0,0,None,0)]*11
while len(w)%16:w.append(pad)
parts=[];names=[]
for i in range(0,len(w),96):
 m=f'Center2GroupWitnessPart{i//96+1}';n=f'center2GroupWitnessPart{i//96+1}';parts.append(m);names.append(n);write(m,header(['Center2GroupRankIndex'])+f'def {n} : List (List (Array (Nat × Nat × Option Nat × Nat))) := '+block(w[i:i+96],wrow,pad)+'\n')
mods+=parts+['Center2GroupWitnessData'];write(mods[-1],header(['Center2GroupRankIndex']+parts)+f'''def center2WitnessBlocks : List (List (Array (Nat × Nat × Option Nat × Nat))) := {' ++ '.join(names)}
def center2Wit (x : FinalCell (223*145)) : Nat × Nat × Option Nat × Nat :=
  let (a,b) := unpack c2Min.positive x.1
  let i := center2RankIndex a b
  if i<{count} then (fastLookup 16 center2WitnessBlocks i)[x.2.val]! else (0,0,none,0)
''')
mods+=['Center2GroupRankData'];write(mods[-1],header(['Center2PhysicalEligible','Center2GraphMixedExact','Center2GraphFullExact','Center2GroupRankValues','Center2GroupWitnessData'])+'''def center2WitNode (x : FinalCell (223*145)) : Fin Center2GraphMixedCount := ⟨(center2Wit x).2.1%Center2GraphMixedCount,Nat.mod_lt _ (by decide)⟩
def center2WitExtra (x : FinalCell (223*145)) := (center2Wit x).2.2.1
def center2WitSlot (x : FinalCell (223*145)) : Fin 11 := ⟨(center2Wit x).2.2.2%11,Nat.mod_lt _ (by decide)⟩
def center2WitRow (x : FinalCell (223*145)) : FinishRow := ⟨center2WitExtra x,(center2WitSlot x).val⟩
def center2MixedTarget (x : FinalCell (223*145)) : FinalCell 223 := (compact.run (center2GraphMixedNode (center2WitNode x)).2.2 (center2WitExtra x).toList,center2WitSlot x)
def center2FreeUnique (a : Fin 223) (b : Fin 145) (z : Fin 11) : Bool := (center2Fiber a).all (fun b' => if Center2Eligible a b' z then decide (b'=b) else true)
def C2FreeEvidence (a : Fin 223) (b : Fin 145) (z : Fin 11) : Prop :=
  rankCell (a,z)<rankLimit ∧ allowed compact (a,z)=true ∧ center2FreeUnique a b z=true ∧ center2GR (witTarget (a,z))<center2GR (a,z)
instance decC2FreeEvidence (a : Fin 223) (b : Fin 145) (z : Fin 11) : Decidable (C2FreeEvidence a b z) := inferInstanceAs (Decidable (rankCell (a,z)<rankLimit ∧ allowed compact (a,z)=true ∧ center2FreeUnique a b z=true ∧ center2GR (witTarget (a,z))<center2GR (a,z)))
def C2MixedEvidence (x : FinalCell (223*145)) (bound : Nat) : Prop :=
  center2GraphMixedMarked (center2WitNode x)=true ∧ (center2GraphMixedNode (center2WitNode x)).2.1=x.1 ∧ center2WitRow x∈finishRows (center2GraphMixedNode (center2WitNode x)).1.val x.2.val ∧ center2GR (center2MixedTarget x)<bound
instance decC2MixedEvidence (x : FinalCell (223*145)) (bound : Nat) : Decidable (C2MixedEvidence x bound) := inferInstanceAs (Decidable (center2GraphMixedMarked (center2WitNode x)=true ∧ (center2GraphMixedNode (center2WitNode x)).2.1=x.1 ∧ center2WitRow x∈finishRows (center2GraphMixedNode (center2WitNode x)).1.val x.2.val ∧ center2GR (center2MixedTarget x)<bound))
def center2SpecialSource : FinalCell (223*145) := (pack (22:Fin 223) (117:Fin 145),0)
def center2SpecialMid : FinalCell (223*145) := (pack (96:Fin 223) (133:Fin 145),0)
def C2Evidence (a : Fin 223) (b : Fin 145) (z : Fin 11) : Prop :=
  ¬ Center2Eligible a b z ∨ allowed compact (a,z)=false ∨ (pack a b,z)=center2SpecialSource ∨
    (if (center2Wit (pack a b,z)).1=1 then C2FreeEvidence a b z else C2MixedEvidence (pack a b,z) (center2GR (a,z)))
instance decC2Evidence (a : Fin 223) (b : Fin 145) (z : Fin 11) : Decidable (C2Evidence a b z) := inferInstanceAs (Decidable (¬ Center2Eligible a b z ∨ allowed compact (a,z)=false ∨ (pack a b,z)=center2SpecialSource ∨ (if (center2Wit (pack a b,z)).1=1 then C2FreeEvidence a b z else C2MixedEvidence (pack a b,z) (center2GR (a,z)))))
def center2GroupCheck (a : Fin 223) (z : Fin 11) : Prop := center2GR (a,z)<Center2GroupLimit ∧ (center2Fiber a).all (fun b => decide (C2Evidence a b z))=true
instance decCenter2GroupCheck (a : Fin 223) (z : Fin 11) : Decidable (center2GroupCheck a z) := inferInstanceAs (Decidable (center2GR (a,z)<Center2GroupLimit ∧ (center2Fiber a).all (fun b => decide (C2Evidence a b z))=true))
''')
# Bound proof cost by summed fiber sizes. Split dense rows into separate
# center ranges, then use a small all-centers structural composition.
chunks=[];i=0;R=223
while i<R:
 k=1;total=len(D['index'][i])
 while i+k<R and k<8 and total+len(D['index'][i+k])<=12:
  total+=len(D['index'][i+k]);k+=1
 chunks.append((i,k,total));i+=k
ss=[];parts=[]
for i,k,total in chunks:
 n=f'center2_group_rank_chunk{i}';parts.append(n)
 if k==1 and total>12:
  sub=[];sn=[]
  for z in range(0,11,3):
   m=min(3,11-z);nm=f'{n}_center{z}';sn.append(nm);sub.append(f'theorem {nm} : ∀ (z : Fin {m}), let j : Fin 11 := ⟨z.val+{z},by have := z.isLt; omega⟩; center2GroupCheck {i} j := by decide +kernel\n#print axioms {nm}\n')
  for z,s in enumerate(sub):
   mod=f'Center2RankDense{i}Part{z+1}';mods.append(mod);write(mod,header(['Center2GroupRankData'])+s)
  s=f'theorem {n} : ∀ (a : Fin 1) (z : Fin 11), let i : Fin 223 := ⟨a.val+{i},by have := a.isLt; omega⟩; center2GroupCheck i z := by\n  intro a z\n  have ha : a=0 := Fin.ext (by have := a.isLt; omega)\n  subst a\n  change center2GroupCheck {i} z\n  have hbound := z.isLt\n'
  for j,z in enumerate(range(0,11,3)):
   m=min(3,11-z);ind='  '+'  '*j
   if z+m<11:s+=f'{ind}by_cases hh{z} : z.val<{z+m}\n';ind+='  ';s+=ind[:-2]+'· '
   else:s+=ind
   s+=f'have hh : z.val-{z}<{m} := by omega\n{ind}have he : (⟨(z.val-{z})+{z},by omega⟩ : Fin 11)=z := Fin.ext (by change z.val-{z}+{z}=z.val; omega)\n{ind}simpa only [he] using ({sn[j]} ⟨z.val-{z},hh⟩)\n'
   if z+m<11:s+=ind[:-2]+'·\n'
  s+=f'#print axioms {n}\n';mod=f'Center2RankDense{i}Exact';ims=[f'Center2RankDense{i}Part{z+1}' for z in range(len(sub))];mods.append(mod);write(mod,header(ims)+s);ss.append((None,mod))
 else:
  ss.append((f'theorem {n} : ∀ (a : Fin {k}) (z : Fin 11), let i : Fin 223 := ⟨a.val+{i},by have := a.isLt; omega⟩; center2GroupCheck i z := by decide +kernel\n#print axioms {n}\n',None))
checks=[m for s,m in ss if m is not None];body=[s for s,m in ss if s is not None]
for i in range(0,len(body),3):
 m=f'Center2GroupRankChecks{i//3+1}';checks.append(m);mods.append(m);write(m,header(['Center2GroupRankData'])+''.join(body[i:i+3]))
s=header(checks)+'theorem center2_group_rank_cert : ∀ (a : Fin 223) (z : Fin 11), center2GroupCheck a z := by\n  intro a z\n  have hbound := a.isLt\n'
for j,(i,k,total) in enumerate(chunks):
 ind='  '+'  '*j
 if i+k<R:s+=f'{ind}by_cases hh{i} : a.val<{i+k}\n';ind+='  ';s+=ind[:-2]+'· '
 else:s+=ind
 s+=f'have hh : a.val-{i}<{k} := by omega\n{ind}have he : (⟨(a.val-{i})+{i},by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-{i}+{i}=a.val; omega)\n{ind}simpa only [he] using ({parts[j]} ⟨a.val-{i},hh⟩ z)\n'
 if i+k<R:s+=ind[:-2]+'·\n'
s+='#print axioms center2_group_rank_cert\n';mods+=['Center2GroupRankExact'];write(mods[-1],s)
(p/'center2-group-rank-modules.txt').write_text('\n'.join(mods)+'\n');print('rank gate modules',len(mods),'chunks',len(chunks),'dense',[(i,total) for i,k,total in chunks if total>12])
