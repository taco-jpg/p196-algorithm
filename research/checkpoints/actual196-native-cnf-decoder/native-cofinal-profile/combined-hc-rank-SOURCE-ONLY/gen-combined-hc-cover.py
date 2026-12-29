"""Positive combined prefix-list/bitmask coverage gates. Each retained
node's assigned bit is verified once in the graph gate. Here only exact
source matching and bit union inclusion are checked, no individual tuple
witness table or full joint graph. Scalar data alone has no proof credit.
"""
from pathlib import Path
import json
p=Path(__file__).resolve().parent;D=json.loads((p/'combined-hc-rank-data.json').read_text());HF=json.loads((p/'head1-fiber-data.json').read_text())['fiber'];CF=json.loads((p/'center2-fiber-data.json').read_text())['fiber'];X=json.loads((p/'combined-cross-data.json').read_text());mp,M=X['headClass'],X['masks'];fib=[[(h,[c for c in CF[a] if M[mp[h]]>>c&1]) for h in HF[a]] for a in range(223)];counts=[sum(len(cs) for h,cs in r) for r in fib];assert sum(counts)==1461
ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
def header(ims):return ''.join('import '+m+'\n' for m in ims)+f'namespace {ns}\nopen Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer\nopen NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 40000\n'
def write(n,s):(p/(n+'.lean')).write_text(s+f'end {ns}\n')
def block(x,fmt,pad,B=16):
 a=list(x)
 while len(a)%B:a.append(pad)
 return '[\n'+',\n'.join('['+','.join(fmt(z) for z in a[i:i+B])+']' for i in range(0,len(a),B))+'\n]'
def lst(x):return '['+','.join(map(str,x))+']'
def idxrow(x):return '['+','.join(f'({b},{i})' for b,i in x)+']'
mods=['HCChoiceIndexData'];write(mods[0],header(['CombinedPhysicalEligible'])+f'''def hcChoiceIndexBlocks : List (List (List (Fin 145 × Nat))) := {block(D['indexByHeadProfile'],idxrow,[])}
def hcChoiceIndex (a : Fin 223) (h : Fin 29) (c : Fin 145) : Nat :=
  ((fastLookup 16 hcChoiceIndexBlocks (fullRankIndex a h)).find? (fun p => p.1==c)).map Prod.snd |>.getD {D['counts']['prefixTriples']}
''')
for k in ('H','C'):
 m='HCChoice'+k+'Data';mods.append(m);write(m,header(['HCChoiceIndexData','HCGraph'+k+'Data'])+f'''def hcChoice{k}Blocks : List (List (List (Fin HCGraph{k}Count))) := {block(D['choices'+k],lst,[])}
def hcChoice{k} (a : Fin 223) (h : Fin 29) (c : Fin 145) : List (Fin HCGraph{k}Count) :=
  fastLookup 16 hcChoice{k}Blocks (hcChoiceIndex a h c)
''')
mods+=['HCCoverData'];write(mods[-1],header(['HCChoiceHData','HCChoiceCData'])+'''def hcSlotMaskOf : List (Fin 11) → Nat
  | [] => 0
  | z::zs => (2^z.val) ||| hcSlotMaskOf zs

theorem hcSlotMaskOf_mem (xs : List (Fin 11)) (z : Fin 11) :
    (hcSlotMaskOf xs).testBit z.val=true ↔ z∈xs := by
  induction xs with
  | nil => simp [hcSlotMaskOf]
  | cons b bs ih =>
    simp only [hcSlotMaskOf,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr ⟨fun h => Fin.ext h.symm,fun h => congrArg Prod.fst h.symm⟩ Iff.rfl

/-- Bit union across selected terminal nodes; no lost witness when a
    center is covered by either list. -/
def hcMaskUnion {A : Type} (f : A → Nat) : List A → Nat
  | [] => 0
  | a::as => f a ||| hcMaskUnion f as

theorem hcMaskUnion_mem {A : Type} (f : A → Nat) (xs : List A) (z : Nat) :
    (hcMaskUnion f xs).testBit z=true ↔ ∃ a∈xs, (f a).testBit z=true := by
  induction xs with
  | nil => simp [hcMaskUnion]
  | cons a as ih =>
    simp only [hcMaskUnion,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    constructor
    · intro h
      rcases h with ha|⟨b,hb,ht⟩
      · exact ⟨a,Or.inl rfl,ha⟩
      · exact ⟨b,Or.inr hb,ht⟩
    · rintro ⟨b,hb,ht⟩
      rcases hb with rfl|hb
      · exact Or.inl ht
      · exact Or.inr ⟨b,hb,ht⟩

def hcRequiredSlot (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11) : Bool :=
  if exceptional a ∨ (a,h)∈fullTransientPairs ∨ (h∈hcHeadOneOnly ∧ c∈hcCenterOneOnly) then false else
    decide (fullHeadSignature h (slotCenter z.val)≠[] ∧ c2Signature c (slotCenter z.val)≠[] ∧ allowed compact (a,z)=true)

def hcRequiredMask (a : Fin 223) (h : Fin 29) (c : Fin 145) : Nat :=
  hcSlotMaskOf ((List.finRange 11).filter (hcRequiredSlot a h c))

theorem hc_required_bit (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11)
    (he : HCEligible a h c z) (ha : allowed compact (a,z)=true) : (hcRequiredMask a h c).testBit z.val=true := by
  apply (hcSlotMaskOf_mem _ z).2
  apply List.mem_filter.mpr
  refine ⟨List.mem_ofFn.mpr ⟨_,rfl⟩,?_⟩
  have hn : ¬ (exceptional a ∨ (a,h)∈fullTransientPairs ∨ (h∈hcHeadOneOnly ∧ c∈hcCenterOneOnly)) := by
    rintro (h|h|h)
    · exact he.2.1 h
    · exact he.2.2.1 h
    · exact he.2.2.2.1 h
  have hp : fullHeadSignature h (slotCenter z.val)≠[] ∧ c2Signature c (slotCenter z.val)≠[] ∧ allowed compact (a,z)=true := ⟨he.2.2.2.2.1,he.2.2.2.2.2,ha⟩
  simp [hcRequiredSlot,hn,hp]

def hcCoveredMask (a : Fin 223) (h : Fin 29) (c : Fin 145) : Nat :=
  hcMaskUnion hcGraphHMask (hcChoiceH a h c) ||| hcMaskUnion hcGraphCMask (hcChoiceC a h c)

def hcChoiceHSourceOK (a : Fin 223) (h : Fin 29) (c : Fin 145) : Bool :=
  (hcChoiceH a h c).all (fun i => decide ((hcGraphHNode i).2.1=hcPack a h c))
def hcChoiceCSourceOK (a : Fin 223) (h : Fin 29) (c : Fin 145) : Bool :=
  (hcChoiceC a h c).all (fun i => decide ((hcGraphCNode i).2.1=hcPack a h c))

def HCCoverGate (a : Fin 223) (h : Fin 29) (c : Fin 145) : Prop :=
  let m := hcRequiredMask a h c
  m=0 ∨ hcChoiceHSourceOK a h c=true ∧ hcChoiceCSourceOK a h c=true ∧ m &&& hcCoveredMask a h c=m
instance decHCCoverGate (a : Fin 223) (h : Fin 29) (c : Fin 145) : Decidable (HCCoverGate a h c) :=
  inferInstanceAs (Decidable (hcRequiredMask a h c=0 ∨ hcChoiceHSourceOK a h c=true ∧ hcChoiceCSourceOK a h c=true ∧ hcRequiredMask a h c &&& hcCoveredMask a h c=hcRequiredMask a h c))

def hcCenters (a : Fin 223) (h : Fin 29) : List (Fin 145) := (center2Fiber a).filter (crossAllowed (crossClassMap h))
def hcHeadCoverCheck (a : Fin 223) (h : Fin 29) : Bool := (hcCenters a h).all (fun c => decide (HCCoverGate a h c))
def hcOldCoverCheck (a : Fin 223) : Bool := (fullFiber a).all (hcHeadCoverCheck a)

#print axioms hcSlotMaskOf_mem
#print axioms hcMaskUnion_mem
#print axioms hc_required_bit
'''.replace('congrArg Prod.fst h.symm','congrArg Fin.val h.symm'))
# Proof extraction; source matching checked once per selected node list.
mods+=['HCCoverMeaning'];write(mods[-1],header(['HCCoverData','HCGraphHExact','HCGraphCExact'])+'''theorem hc_cover_gate_sound (a : Fin 223) (h : Fin 29) (c : Fin 145) (z : Fin 11)
    (hg : HCCoverGate a h c) (he : HCEligible a h c z) (ha : allowed compact (a,z)=true) :
    (∃ b, CofinalBetween hcProfile fullProfile (hcPack a h c,z) b ∧ hcRankH b<hcMinRank (hcPack a h c,z)) ∨
    (∃ b, CofinalBetween hcProfile center2Profile (hcPack a h c,z) b ∧ hcRankC b<hcMinRank (hcPack a h c,z)) := by
  have hb := hc_required_bit a h c z he ha
  rcases hg with h0|⟨hh,hc,hm⟩
  · rw [h0] at hb; simp at hb
  · have ht := congrArg (fun n : Nat => n.testBit z.val) hm
    change (hcRequiredMask a h c &&& hcCoveredMask a h c).testBit z.val=(hcRequiredMask a h c).testBit z.val at ht
    rw [Nat.testBit_and,hb] at ht
    have hcov : (hcCoveredMask a h c).testBit z.val=true := by simpa using ht
    rw [hcCoveredMask,Nat.testBit_or,Bool.or_eq_true] at hcov
    rcases hcov with hx|hx
    · obtain ⟨i,hi,hm⟩ := (hcMaskUnion_mem hcGraphHMask (hcChoiceH a h c) z.val).1 hx
      have hs : (hcGraphHNode i).2.1=hcPack a h c := of_decide_eq_true ((List.all_eq_true.mp hh) i hi)
      have H := hcGraphH_mask_sound i z hm
      rw [hs] at H
      exact Or.inl H
    · obtain ⟨i,hi,hm⟩ := (hcMaskUnion_mem hcGraphCMask (hcChoiceC a h c) z.val).1 hx
      have hs : (hcGraphCNode i).2.1=hcPack a h c := of_decide_eq_true ((List.all_eq_true.mp hc) i hi)
      have H := hcGraphC_mask_sound i z hm
      rw [hs] at H
      exact Or.inr H

#print axioms hc_cover_gate_sound
''')
# Gate checks. Dense old6/22 each use separate head-specific checks;
# remaining old states grouped by small total candidate triple count.
chunks=[];i=0
while i<223:
 if counts[i]>30:chunks.append((i,1));i+=1;continue
 k=1;total=counts[i]
 while i+k<223 and k<8 and counts[i+k]<=30 and total+counts[i+k]<=24:total+=counts[i+k];k+=1
 chunks.append((i,k));i+=k
parts=[];checks=[];ordinary=[]
for i,k in chunks:
 n=f'hc_cover_chunk{i}';parts.append(n)
 if k==1 and counts[i]>30:
  # Keep each dense head's ≤26 center candidates in its own finite check,
  # group small heads only within a module cost cap24 candidate triples.
  hs=[];names=[];batch=[];cost=0;idx=0
  def flush():
   global batch,cost,idx
   if batch:
    m=f'HCCoverDense{i}Part{idx+1}';mods.append(m);names.append(m);write(m,header(['HCCoverData'])+''.join(batch));idx+=1;cost=0;batch=[]
  for h,cs in fib[i]:
   if batch and cost+len(cs)>24:flush()
   q=f'hc_cover_dense{i}_head{h}';hs.append(q);batch.append(f'theorem {q} : hcHeadCoverCheck {i} {h}=true := by decide +kernel\n#print axioms {q}\n');cost+=len(cs)
  flush()
  m=f'HCCoverDense{i}Exact';mods.append(m);checks.append(m);s=header(names)+f'theorem {n} : ∀ (a : Fin 1), let i : Fin 223 := ⟨a.val+{i},by have := a.isLt; omega⟩; hcOldCoverCheck i=true := by\n  intro a\n  have ha : a=0 := Fin.ext (by have := a.isLt; omega)\n  subst a\n  change hcOldCoverCheck {i}=true\n  unfold hcOldCoverCheck\n  have he : fullFiber {i}={lst(HF[i])} := by decide +kernel\n  rw [he]\n  simp only [List.all_cons,List.all_nil,'+','.join(hs)+',Bool.true_and]\n#print axioms '+n+'\n';write(m,s)
 else:ordinary.append(f'theorem {n} : ∀ (a : Fin {k}), let i : Fin 223 := ⟨a.val+{i},by have := a.isLt; omega⟩; hcOldCoverCheck i=true := by decide +kernel\n#print axioms {n}\n')
for i in range(0,len(ordinary),2):
 m=f'HCCoverChecks{i//2+1}';mods.append(m);checks.append(m);write(m,header(['HCCoverData'])+''.join(ordinary[i:i+2]))
s=header(checks)+'''theorem hc_cover_cert : ∀ (a : Fin 223), hcOldCoverCheck a=true := by
  intro a
  have hbound := a.isLt
'''
for j,(i,k) in enumerate(chunks):
 ind='  '+'  '*j
 if i+k<223:s+=f'{ind}by_cases hh{i} : a.val<{i+k}\n';ind+='  ';s+=ind[:-2]+'· '
 else:s+=ind
 s+=f'have hh : a.val-{i}<{k} := by omega\n{ind}have he : (⟨(a.val-{i})+{i},by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-{i}+{i}=a.val; omega)\n{ind}simpa only [he] using ({parts[j]} ⟨a.val-{i},hh⟩)\n'
 if i+k<223:s+=ind[:-2]+'·\n'
s+='''#print axioms hc_cover_cert

theorem hc_cover_cert_member (a : Fin 223) (h : Fin 29) (c : Fin 145)
    (hm : (h,c)∈hcFiber a) : HCCoverGate a h c := by
  obtain ⟨hh,hc,hcross⟩ := (hc_fiber_mem a h c).1 hm
  have hH := (List.all_eq_true.mp (hc_cover_cert a)) h hh
  have hC : c∈hcCenters a h := List.mem_filter.mpr ⟨hc,hcross⟩
  exact of_decide_eq_true ((List.all_eq_true.mp hH) c hC)
#print axioms hc_cover_cert_member
''';mods+=['HCCoverExact'];write(mods[-1],s)
(p/'combined-hc-cover-modules.txt').write_text('\n'.join(mods)+'\n');print('cover modules',len(mods),'old chunks',len(chunks),'dense',[(i,counts[i]) for i,k in chunks if counts[i]>30])
