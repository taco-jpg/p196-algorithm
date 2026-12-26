import P196.Boundaries.V3Junctions.RefillSupply.RetainedSuffix

/-! A nonempty source-derived supply class for the retained-two-V branch.
Every bounded earlier prefix is allowed before the literal suffix14,14.
The returned prefix grows; this file does not assert that the suffix
regenerates or that the RIGHT cap returns. -/
namespace V3RefillSupply.Fourteen
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary V3RefillFibre.Suffix
open V3RefillFibre.BufferedPair V3SourceConnection.WeakRefill
open V3RefillSupply.RetainedSuffix
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem odd_bound (t d : Nat) (P : List Nat) : ∀ v ∈ leftOdd t P d, v≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    have h := norm_digit_lt 10 (by decide) P (mwcU 10 (B t) (U t)) v hv
    omega
  · intro v hv
    have h := norm_digit_lt 10 (by decide) P.reverse d v (List.mem_reverse.mp hv)
    omega

private theorem stem_bound (t : Nat) (P : List Nat) (z : Nat) : ∀ v ∈ stem t P z, v≤18 := by
  intro v hv
  apply V3NeutralChannel.Recharge.leftPrefix_bounded t (P++[z]) ((buffer t).headD 0) v
  change v ∈ middle t (P++[z])
  rw [middle_suffix]
  exact List.mem_append_left _ hv

private theorem low_le (t : Nat) (P : List Nat) (hP : ∀ v ∈ P, v≤18) : lowCarry t P≤1 :=
  norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le

private theorem buffer_zero (t : Nat) (ht : t%6=0) : buffer t=[14,8,8] := by
  simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
private theorem buffer_two (t : Nat) (ht : t%6=2) : buffer t=[8,14,8] := by
  simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
private theorem buffer_four (t : Nat) (ht : t%6=4) : buffer t=[8,8,14] := by
  simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]

private theorem middle_fourteens (t : Nat) (P : List Nat)
    (ht : t%6=0) (hP : ∀ v ∈ P, v≤18) :
    middle t (P++[14,14])=stem t P 14++[10,10] := by
  have he := low_le t P hP
  have hd : (14+lowCarry t P)/10=1 := by omega
  have hm : (14+lowCarry t P)%10=4+lowCarry t P := by omega
  have hn : norm 10 [14,14] (lowCarry t P)=([4+lowCarry t P,5],1) := by
    simp [norm_cons,norm_nil,hd,hm]
  have hh : norm 10 [14,14] 1=([5,5],1) := by decide +kernel
  have hb := buffer_zero t ht
  unfold middle V3NeutralChannel.Recharge.leftPrefix
  rw [hb]
  simp only [List.headD_cons,Nat.reduceDiv,List.reverse_append,norm_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
  change List.zipWith (· + ·)
    (((norm 10 P (mwcU 10 (B t) (U t))).1++(norm 10 [14,14] (lowCarry t P)).1)++
      [(14+(norm 10 [14,14] (lowCarry t P)).2)%10])
    ((norm 10 (U t).reverse (norm 10 P.reverse (norm 10 [14,14] 1).2).2).1.headD 0::
      ((norm 10 P.reverse (norm 10 [14,14] 1).2).1.reverse++(norm 10 [14,14] 1).1.reverse))=_
  rw [hn,hh]
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
    Nat.reduceAdd,Nat.reduceMod]
  have hlen : ((norm 10 P (mwcU 10 (B t) (U t))).1++[4+lowCarry t P]).length=
      ((norm 10 (U t).reverse (norm 10 P.reverse 1).2).1.headD 0::
        (norm 10 P.reverse 1).1.reverse).length := by simp [norm_length,Nat.add_comm]
  have ha : ((norm 10 P (mwcU 10 (B t) (U t))).1++[4+lowCarry t P,5])++[5]=
      ((norm 10 P (mwcU 10 (B t) (U t))).1++[4+lowCarry t P])++[5,5] := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [ha]
  change List.zipWith (· + ·)
    (((norm 10 P (mwcU 10 (B t) (U t))).1++[4+lowCarry t P])++[5,5])
    (((norm 10 (U t).reverse (norm 10 P.reverse 1).2).1.headD 0::
      (norm 10 P.reverse 1).1.reverse)++[5,5])=_
  rw [List.zipWith_append hlen]
  simp only [stem,hb,List.headD_cons,Nat.reduceDiv,Nat.reduceAdd,hm,
    List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left]

private theorem stem_small (t z a : Nat) (P : List Nat)
    (ht : t%6=2) (hz : z≤8) (ha : a≤9) (hP : ∀ v ∈ P, v≤18) :
    stem t (P++[z]) a=stem t P z++[a+z] := by
  have he := low_le t P hP
  have hs : z+lowCarry t P<10 := by omega
  have hn : norm 10 [z] (lowCarry t P)=([z+lowCarry t P],0) := by
    simp [norm_cons,norm_nil,Nat.div_eq_of_lt hs,Nat.mod_eq_of_lt hs]
  have hzs : z<10 := by omega
  have has : a<10 := by omega
  have hh : norm 10 [z] 0=([z],0) := by simp [norm_cons,norm_nil,Nat.mod_eq_of_lt hzs,Nat.div_eq_of_lt hzs]
  have hb := buffer_two t ht
  unfold stem
  rw [hb]
  simp only [List.headD_cons,Nat.reduceDiv,Nat.add_zero,Nat.div_eq_of_lt has,Nat.div_eq_of_lt hzs,List.reverse_append,norm_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
  have hlow : lowCarry t (P++[z])=0 := by
    simp only [lowCarry,norm_append]
    change (norm 10 [z] (lowCarry t P)).2=0
    rw [hn]
  have hrev : norm 10 (z::P.reverse) 0=
      (z::(norm 10 P.reverse 0).1,(norm 10 P.reverse 0).2) := by
    simp [norm_cons,Nat.mod_eq_of_lt hzs,Nat.div_eq_of_lt hzs]
  rw [hlow,hrev]
  simp only [List.reverse_cons,Nat.add_zero,Nat.mod_eq_of_lt has]
  change List.zipWith (· + ·)
    (((norm 10 P (mwcU 10 (B t) (U t))).1++(norm 10 [z] (lowCarry t P)).1)++[a])
    ((norm 10 (U t).reverse (norm 10 P.reverse 0).2).1.headD 0::
      ((norm 10 P.reverse 0).1.reverse++[z]))=_
  rw [hn]
  have hlen : ((norm 10 P (mwcU 10 (B t) (U t))).1++[z+lowCarry t P]).length=
      ((norm 10 (U t).reverse (norm 10 P.reverse 0).2).1.headD 0::
        (norm 10 P.reverse 0).1.reverse).length := by simp [norm_length,Nat.add_comm]
  change List.zipWith (· + ·)
    (((norm 10 P (mwcU 10 (B t) (U t))).1++[z+lowCarry t P])++[a])
    (((norm 10 (U t).reverse (norm 10 P.reverse 0).2).1.headD 0::
      (norm 10 P.reverse 0).1.reverse)++[z])=_
  rw [List.zipWith_append hlen]
  simp only [Nat.mod_eq_of_lt hs,List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd]

private theorem low_ten (t : Nat) (P : List Nat) (hP : ∀ v ∈ P, v≤18) :
    lowCarry t (P++[10])=1 := by
  have he := low_le t P hP
  simp only [lowCarry,norm_append,norm_cons,norm_nil]
  change (10+lowCarry t P)/10=1
  omega

private theorem odd_last (t z d : Nat) (P : List Nat) :
    leftOdd t (P++[z]) d=
      leftOdd t P ((z+d)/10)++[(z+lowCarry t P)%10+(z+d)%10] := by
  unfold leftOdd
  simp only [norm_append,norm_cons,norm_nil,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append,List.reverse_reverse,
    List.reverse_cons]
  rw [List.zipWith_append (by simp [norm_length])]
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left]
  rfl

def cutStem (t : Nat) (P : List Nat) : List Nat := stem t P 14
def oddStem (t : Nat) (P : List Nat) : List Nat := leftOdd (t+1) (cutStem t P++[10]) 1
def retainedStem (t : Nat) (P : List Nat) : List Nat := stem (t+2) (oddStem t P) 2
def returnedStem (t : Nat) (P : List Nat) : List Nat := leftOdd (t+3) (retainedStem t P) 1

/-- Every bounded source before suffix14,14 forces both actual supply
carries. No initial or later carry is selected independently. -/
private theorem fourteen_pair_post_stem (t : Nat) (P : List Nat)
    (ht : t%6=0) (hP : ∀ v ∈ P, v≤18) :
    firstExit t (P++[14,14])=1 ∧
      postStem t (P++[14,14])=retainedStem t P++[10] := by
  have hm := middle_fourteens t P ht hP
  have hT : ∀ v ∈ stem t P 14, v≤18 := stem_bound _ _ _
  have hT10 : ∀ v ∈ stem t P 14++[10], v≤18 := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hT v hv
    · simp only [List.mem_singleton] at hv
      omega
  have hlow := low_ten (t+1) (stem t P 14) hT
  have hfirst : firstExit t (P++[14,14])=1 := by
    unfold firstExit
    rw [hm]
    have ha : stem t P 14++[10,10]=(stem t P 14++[10])++[10] := by simp
    rw [ha]
    exact low_ten (t+1) _ hT10
  let Q := leftOdd (t+1) (stem t P 14++[10]) 1
  have hQ : ∀ v ∈ Q, v≤18 := odd_bound _ _ _
  have hA : advance t (P++[14,14])=Q++[2] := by
    unfold advance
    rw [hm]
    have ha : stem t P 14++[10,10]=(stem t P 14++[10])++[10] := by simp
    rw [ha,odd_last,hlow]
  have hS : postStem t (P++[14,14])=stem (t+2) Q 2++[10] := by
    unfold postStem
    rw [hfirst,hA]
    simpa only [Nat.reduceAdd] using stem_small (t+2) 2 8 Q (by omega) (by decide) (by decide) hQ
  exact ⟨hfirst,hS⟩

/-- The two required supply carries come from the complete finite source. -/
theorem fourteen_pair_actual_carries (t : Nat) (P : List Nat)
    (ht : t%6=0) (hP : ∀ v ∈ P, v≤18) :
    firstExit t (P++[14,14])=1 ∧ postExit t (P++[14,14])=1 := by
  obtain ⟨hfirst,hS⟩ := fourteen_pair_post_stem t P ht hP
  refine ⟨hfirst,?_⟩
  unfold postExit
  rw [hS]
  exact low_ten (t+3) _ (stem_bound _ _ _)

/-- The literal suffix supplies the additional buffer with a growing
outside prefix. This proves supply, not regeneration of suffix14,14 or a
returning cap. The new outside prefix is two coefficients longer than the
complete source P++[14,14]. -/
theorem fourteen_pair_supplies_buffer (t : Nat) (P : List Nat)
    (ht : t%6=0) (hP : ∀ v ∈ P, v≤18) :
    advance (t+2) (returnedPrefix t (P++[14,14]))=
      suppliedPrefix t (P++[14,14])++buffer (t+4) ∧
      (suppliedPrefix t (P++[14,14])).length=P.length+4 := by
  have hc := fourteen_pair_actual_carries t P ht hP
  have hs := (reached_post_suffix t (P++[14,14]) ht).2.2
  have hb := buffer_four (t+4) (by omega)
  constructor
  · simpa only [hc.1,hc.2,hb,Nat.reduceMul,Nat.reduceAdd] using hs
  · simp [suppliedPrefix,postStem,stem,advance,middle,leftOdd,
      V3NeutralChannel.Recharge.leftPrefix,norm_length,Nat.add_assoc]

private theorem retained_exit_zero (t : Nat) (P : List Nat) (ht : t%6=0) :
    lowCarry (t+3) (retainedStem t P)=0 := by
  have he := low_le (t+1) (cutStem t P) (stem_bound _ _ _)
  let e := lowCarry (t+1) (cutStem t P)
  have he1 : e≤1 := he
  have hs : oddStem t P=leftOdd (t+1) (cutStem t P) 1++[1+e] := by
    unfold oddStem
    rw [odd_last]
    have hm : (10+e)%10=e := by omega
    change leftOdd (t+1) (cutStem t P) 1++[(10+e)%10+1]=_
    rw [hm]
    congr 2
    omega
  have hmid : retainedStem t P=
      stem (t+2) (leftOdd (t+1) (cutStem t P) 1) (1+e)++[3+e] := by
    unfold retainedStem
    rw [hs]
    have h := stem_small (t+2) (1+e) 2 (leftOdd (t+1) (cutStem t P) 1)
      (by omega) (by omega) (by decide) (odd_bound _ _ _)
    simpa only [←Nat.add_assoc,Nat.reduceAdd] using h
  have hc := low_le (t+3) (stem (t+2) (leftOdd (t+1) (cutStem t P) 1) (1+e))
    (stem_bound _ _ _)
  rw [hmid]
  simp only [lowCarry,norm_append,norm_cons,norm_nil]
  change (3+e+lowCarry (t+3)
    (stem (t+2) (leftOdd (t+1) (cutStem t P) 1) (1+e)))/10=0
  omega

/-- The supplied prefix returns with terminal1, not suffix14,14.
The preceding word is an explicit actual finite normalization update. -/
theorem fourteen_pair_returns_one (t : Nat) (P : List Nat)
    (ht : t%6=0) (hP : ∀ v ∈ P, v≤18) :
    suppliedPrefix t (P++[14,14])=returnedStem t P++[1] := by
  have hs := (fourteen_pair_post_stem t P ht hP).2
  unfold suppliedPrefix
  rw [hs,odd_last,retained_exit_zero t P ht]
  rfl

/-- At the next phase4 buffer update, the returned terminal1 produces
neutral9. Its actual outgoing carry is exactly that of the complete
computed preceding stem, which remains the next closure obligation. -/
theorem fourteen_pair_next_carry (t : Nat) (P : List Nat)
    (ht : t%6=0) (hP : ∀ v ∈ P, v≤18) :
    lowCarry (t+5) (middle (t+4) (suppliedPrefix t (P++[14,14])))=
      lowCarry (t+5) (stem (t+4) (returnedStem t P) 1) := by
  have hs := fourteen_pair_returns_one t P ht hP
  have hb := buffer_four (t+4) (by omega)
  have hr : ∀ v ∈ returnedStem t P, v≤18 := odd_bound _ _ _
  have hc := low_le (t+4) (returnedStem t P) hr
  have hl : lowCarry (t+4) (returnedStem t P++[1])=0 := by
    simp only [lowCarry,norm_append,norm_cons,norm_nil]
    change (1+lowCarry (t+4) (returnedStem t P))/10=0
    omega
  have hlast : lastMiddle (t+4) (returnedStem t P) 1=9 := by
    simp only [lastMiddle,hb,List.headD_cons,hl,Nat.add_zero,
      Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd]
  have he := low_le (t+5) (stem (t+4) (returnedStem t P) 1) (stem_bound _ _ _)
  rw [hs]
  have h := middle_actual_exit (t+4) (returnedStem t P) 1
  rw [hlast] at h
  have hdiv : (9+lowCarry (t+5) (stem (t+4) (returnedStem t P) 1))/10=
      lowCarry (t+5) (stem (t+4) (returnedStem t P) 1) := by omega
  simpa only [Nat.add_assoc,Nat.reduceAdd,hdiv] using h

#print axioms fourteen_pair_actual_carries
#print axioms fourteen_pair_supplies_buffer
#print axioms fourteen_pair_returns_one
#print axioms fourteen_pair_next_carry
end V3RefillSupply.Fourteen
