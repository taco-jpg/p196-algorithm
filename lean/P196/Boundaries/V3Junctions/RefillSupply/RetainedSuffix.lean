import P196.Boundaries.V3Junctions.RefillCompatibility.PostCarry

/-! Literal supply of an additional complementary V tile after a reached
refill. The two relevant carries are actual normalized finite-prefix exits.
The sufficient source suffix is not assumed to return or persist. -/
namespace V3RefillSupply.RetainedSuffix
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary V3RefillFibre.Suffix
open V3RefillFibre.BufferedPair V3SourceConnection.WeakRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def firstExit (t : Nat) (P : List Nat) : Nat := lowCarry (t+1) (middle t P)
def postStem (t : Nat) (P : List Nat) : List Nat :=
  stem (t+2) (advance t P) (7+firstExit t P)
def postExit (t : Nat) (P : List Nat) : Nat := lowCarry (t+3) (postStem t P)
def suppliedPrefix (t : Nat) (P : List Nat) : List Nat := leftOdd (t+3) (postStem t P) 1

private theorem odd_bound (t d : Nat) (P : List Nat) : ∀ v ∈ leftOdd t P d, v≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    have h := norm_digit_lt 10 (by decide) P (mwcU 10 (B t) (U t)) v hv
    omega
  · intro v hv
    have h := norm_digit_lt 10 (by decide) P.reverse d v (List.mem_reverse.mp hv)
    omega

private theorem middle_bound (t : Nat) (P : List Nat) : ∀ v ∈ middle t P, v≤18 :=
  V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _

private theorem stem_bound (t : Nat) (P : List Nat) (z : Nat) : ∀ v ∈ stem t P z, v≤18 := by
  intro v hv
  apply middle_bound t (P++[z]) v
  rw [middle_suffix]
  exact List.mem_append_left _ hv

private theorem low_le (t : Nat) (P : List Nat) (hP : ∀ v ∈ P, v≤18) : lowCarry t P≤1 :=
  norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le

private theorem buffer_zero (t : Nat) (ht : t%6=0) : buffer t=[14,8,8] := by
  simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
private theorem buffer_one (t : Nat) (ht : t%6=1) : buffer t=[13,16,13] := by
  simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
private theorem buffer_two (t : Nat) (ht : t%6=2) : buffer t=[8,14,8] := by
  simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
private theorem buffer_four (t : Nat) (ht : t%6=4) : buffer t=[8,8,14] := by
  simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]

private theorem refill_suffix (t : Nat) (P : List Nat) (ht : t%6=0) :
    returnedPrefix t P=advance t P++[7+firstExit t P,14,8] := by
  have hc := low_le (t+1) (middle t P) (middle_bound _ _)
  change firstExit t P≤1 at hc
  have hn : norm 10 [13,16,13] (firstExit t P)=([3+firstExit t P,7,4],1) := by
    have hd : (13+firstExit t P)/10=1 := by omega
    have hm : (13+firstExit t P)%10=3+firstExit t P := by omega
    simp [norm_cons,norm_nil,hd,hm]
  have hh : norm 10 [13,16,13] 1=([4,7,4],1) := by decide +kernel
  have hb := buffer_one (t+1) (by omega)
  unfold returnedPrefix leftOdd
  rw [hb]
  simp only [List.reverse_append,norm_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append]
  change List.zipWith (· + ·)
      ((norm 10 (middle t P) (mwcU 10 (B (t+1)) (U (t+1)))).1 ++
        (norm 10 [13,16,13] (firstExit t P)).1)
      ((norm 10 (middle t P).reverse (norm 10 [13,16,13] 1).2).1.reverse ++
        (norm 10 [13,16,13] 1).1.reverse)=_
  rw [hn,hh,List.zipWith_append (by simp [norm_length])]
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
    List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd]
  change advance t P++[(3+firstExit t P)+4,14,8]=_
  congr 2
  omega

private theorem post_middle_suffix (t c : Nat) (P : List Nat)
    (ht : t%6=2) (hc : c≤1) (hP : ∀ v ∈ P, v≤18) :
    middle t (P++[7+c,14,8])=stem t P (7+c)++[12+c,13,16] := by
  have he := low_le t P hP
  have hsmall : 7+c+lowCarry t P<10 := by omega
  have hn : norm 10 [7+c,14,8] (lowCarry t P)=([7+c+lowCarry t P,4,9],0) := by
    simp [norm_cons,norm_nil,Nat.div_eq_of_lt hsmall,Nat.mod_eq_of_lt hsmall]
  have h8 : 8+c<10 := by omega
  have hh : norm 10 [8,14,7+c] 0=([8,4,8+c],0) := by
    simp [norm_cons,norm_nil,show 7+c+1=8+c by omega,Nat.div_eq_of_lt h8,Nat.mod_eq_of_lt h8]
  have hb := buffer_two t ht
  unfold middle V3NeutralChannel.Recharge.leftPrefix
  rw [hb]
  simp only [List.headD_cons,Nat.reduceDiv,List.reverse_append,norm_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
  change List.zipWith (· + ·)
    (((norm 10 P (mwcU 10 (B t) (U t))).1++(norm 10 [7+c,14,8] (lowCarry t P)).1)++
      [(8+(norm 10 [7+c,14,8] (lowCarry t P)).2)%10])
    ((norm 10 (U t).reverse (norm 10 P.reverse (norm 10 [8,14,7+c] 0).2).2).1.headD 0::
      ((norm 10 P.reverse (norm 10 [8,14,7+c] 0).2).1.reverse++
        (norm 10 [8,14,7+c] 0).1.reverse))=_
  rw [hn,hh]
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,Nat.add_zero,Nat.reduceMod]
  have hlen :
      ((norm 10 P (mwcU 10 (B t) (U t))).1++[7+c+lowCarry t P]).length=
      ((norm 10 (U t).reverse (norm 10 P.reverse 0).2).1.headD 0::
        (norm 10 P.reverse 0).1.reverse).length := by simp [norm_length,Nat.add_comm]
  have ha : ((norm 10 P (mwcU 10 (B t) (U t))).1++[7+c+lowCarry t P,4,9])++[8]=
      ((norm 10 P (mwcU 10 (B t) (U t))).1++[7+c+lowCarry t P])++[4,9,8] := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [ha]
  change List.zipWith (· + ·)
    (((norm 10 P (mwcU 10 (B t) (U t))).1++[7+c+lowCarry t P])++[4,9,8])
    (((norm 10 (U t).reverse (norm 10 P.reverse 0).2).1.headD 0::
      (norm 10 P.reverse 0).1.reverse)++[8+c,4,8])=_
  rw [List.zipWith_append hlen]
  have h7 : 7+c<10 := by omega
  simp only [stem,hb,List.headD_cons,Nat.reduceDiv,Nat.add_zero,
    Nat.div_eq_of_lt h7,Nat.mod_eq_of_lt hsmall,
    List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd]
  have ha : 4+(8+c)=12+c := by omega
  rw [ha]

private theorem post_odd_suffix (t c : Nat) (P : List Nat)
    (hc : c≤1) (hP : ∀ v ∈ P, v≤18) :
    leftOdd t (P++[12+c,13,16]) 1=
      leftOdd t P 1++[5+2*c+lowCarry t P,8,14] := by
  have he := low_le t P hP
  have hd : (12+c+lowCarry t P)/10=1 := by omega
  have hm : (12+c+lowCarry t P)%10=2+c+lowCarry t P := by omega
  have hn : norm 10 [12+c,13,16] (lowCarry t P)=([2+c+lowCarry t P,4,7],1) := by
    simp [norm_cons,norm_nil,hd,hm]
  have hc3 : 3+c<10 := by omega
  have hh : norm 10 [16,13,12+c] 1=([7,4,3+c],1) := by
    simp [norm_cons,norm_nil,show 12+c+1=13+c by omega,
      show (13+c)%10=3+c by omega,show (13+c)/10=1 by omega]
  unfold leftOdd
  simp only [List.reverse_append,norm_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append]
  change List.zipWith (· + ·)
    ((norm 10 P (mwcU 10 (B t) (U t))).1++(norm 10 [12+c,13,16] (lowCarry t P)).1)
    ((norm 10 P.reverse (norm 10 [16,13,12+c] 1).2).1.reverse++
      (norm 10 [16,13,12+c] 1).1.reverse)=_
  rw [hn,hh,List.zipWith_append (by simp [norm_length])]
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
    List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd]
  congr 2
  omega

/-- Exact reached-source suffix with both actual carry dependencies.
This is a full finite-word factorization, not only a residue or length. -/
theorem reached_post_suffix (t : Nat) (P : List Nat) (ht : t%6=0) :
    firstExit t P≤1 ∧ postExit t P≤1 ∧
    advance (t+2) (returnedPrefix t P)=
      suppliedPrefix t P++[5+2*firstExit t P+postExit t P,8,14] := by
  have hc : firstExit t P≤1 := low_le _ _ (middle_bound _ _)
  have hA : ∀ v ∈ advance t P, v≤18 := odd_bound _ _ _
  have hT : ∀ v ∈ postStem t P, v≤18 := stem_bound _ _ _
  have hd : postExit t P≤1 := low_le _ _ hT
  refine ⟨hc,hd,?_⟩
  have hs := refill_suffix t P ht
  have hm := post_middle_suffix (t+2) (firstExit t P) (advance t P) (by omega) hc hA
  have ho := post_odd_suffix (t+3) (firstExit t P) (postStem t P) hc hT
  unfold advance
  rw [hs,hm]
  simpa only [suppliedPrefix,postStem,postExit,Nat.add_assoc] using ho

/-- Absorbing a second complementary V tile into the RIGHT cap is
possible in this reached suffix exactly when both actual carries are1. -/
theorem reached_extra_buffer_iff (t : Nat) (P : List Nat) (ht : t%6=0) :
    (∃ Q, advance (t+2) (returnedPrefix t P)=Q++buffer (t+4)) ↔
      firstExit t P=1 ∧ postExit t P=1 := by
  obtain ⟨hc,hd,hs⟩ := reached_post_suffix t P ht
  have hb := buffer_four (t+4) (by omega)
  constructor
  · rintro ⟨Q,hQ⟩
    have h := congrArg (fun L : List Nat => L.reverse.take 3) (hs.symm.trans hQ)
    simp only [hb,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,List.cons_append,List.nil_append,List.take_succ_cons,List.take_zero,List.cons.injEq,
      true_and,and_true] at h
    omega
  · rintro ⟨h1,h2⟩
    refine ⟨suppliedPrefix t P,?_⟩
    simpa only [h1,h2,hb,Nat.reduceMul,Nat.reduceAdd] using hs

#print axioms reached_post_suffix
#print axioms reached_extra_buffer_iff
end V3RefillSupply.RetainedSuffix
