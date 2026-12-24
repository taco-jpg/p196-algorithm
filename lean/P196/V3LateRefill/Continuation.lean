import P196.V3LateRefill.Absorption
import P196.V3LateRefill.RightRun

/-! Complete physical continuation from the phase10 absorbed cap to the
phase14 source. Exact prefix operators determine all intermediate carries.
Only the two actual odd LEFT ports remain as explicit physical guards. -/
namespace V3LateRefill.Continuation
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3MovingRecharge.Ordinary
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary V3RefillFibre.Suffix
open V3SourceConnection.Regroup V3LateRefill.RightRefund V3LateRefill.RightRun
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem append_bound (P Q : List Nat)
    (hP : ∀ z ∈ P,z≤18) (hQ : ∀ z ∈ Q,z≤18) :
    ∀ z ∈ P++Q,z≤18 := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact hP z hz
  · exact hQ z hz

private theorem dual_bound (R : List Nat) : ∀ z ∈ dual R,z≤18 := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  omega

private theorem low_le (t : Nat) (P : List Nat)
    (hP : ∀ z ∈ P,z≤18) : lowCarry t P≤1 :=
  norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le

private theorem odd_bound (t d : Nat) (P : List Nat) :
    ∀ z ∈ leftOdd t P d,z≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P _ z hz
    omega
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P.reverse d z (List.mem_reverse.mp hz)
    omega

private theorem correlated_bound (P R : List Nat) (q : Nat)
    (hP : ∀ z ∈ P,z≤18) (hR : ∀ z ∈ R,z≤18) :
    ∀ z ∈ correlated P q R,z≤18 :=
  V3MovingRecharge.word_bound _ _ _ (append_bound _ _ hP (dual_bound R)) hR

private theorem stem_bound (t : Nat) (A : List Nat) :
    ∀ z ∈ stem t A 14,z≤18 := by
  intro z hz
  apply V3NeutralChannel.Recharge.leftPrefix_bounded t (A++[14]) ((buffer t).headD 0) z
  change z ∈ middle t (A++[14])
  rw [middle_suffix]
  exact List.mem_append_left _ hz

private theorem last_middle (t : Nat) (A : List Nat)
    (ht : t%6=4) (hA : ∀ z ∈ A,z≤18) : lastMiddle t A 14=13 := by
  have hc := low_le t A hA
  have hz : lowCarry t (A++[14])=1 := by
    simp only [lowCarry,norm_append,norm_cons,norm_nil]
    change (14+lowCarry t A)/10=1
    omega
  have hb : buffer t=[8,8,14] := by
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  simp [lastMiddle,hb,hz]

def firstStem (t : Nat) (A : List Nat) : List Nat :=
  leftOdd (t+1) (stem t A 14) 1

def firstLast (t : Nat) (A : List Nat) : Nat :=
  7+lowCarry (t+1) (stem t A 14)

def firstPrefix (t : Nat) (A : List Nat) : List Nat :=
  advance t (A++[14])

def secondPrefix (t : Nat) (A : List Nat) : List Nat :=
  evenPrefix (t+2) (firstPrefix t A) [1,14,14,1,10,9,11] 4

def thirdPrefix (t : Nat) (A : List Nat) : List Nat :=
  leftOdd (t+3) (secondPrefix t A) 1

theorem first_last_bounds (t : Nat) (A : List Nat) :
    7≤firstLast t A ∧ firstLast t A≤8 := by
  have hc := low_le (t+1) (stem t A 14) (stem_bound t A)
  unfold firstLast
  omega

/-- The exact odd image of the actual terminal14 middle prefix. -/
theorem first_shape (t : Nat) (A : List Nat)
    (ht : t%6=4) (hA : ∀ z ∈ A,z≤18) :
    firstPrefix t A=firstStem t A++[firstLast t A] := by
  have hl := last_middle t A ht hA
  have hc := low_le (t+1) (stem t A 14) (stem_bound t A)
  have hm : (13+lowCarry (t+1) (stem t A 14))%10=
      3+lowCarry (t+1) (stem t A 14) := by omega
  unfold firstPrefix
  rw [advance_suffix,hl]
  simp only [nextLast,hl,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hm,
    firstStem,firstLast]
  congr 2
  omega

theorem first_exit_zero (t : Nat) (A : List Nat)
    (ht : t%6=4) (hA : ∀ z ∈ A,z≤18) :
    lowCarry (t+2) (firstPrefix t A)=0 := by
  have hz := first_last_bounds t A
  have hc := low_le (t+2) (firstStem t A) (odd_bound _ _ _)
  rw [first_shape t A ht hA]
  simp only [lowCarry,norm_append,norm_cons,norm_nil]
  change (firstLast t A+lowCarry (t+2) (firstStem t A))/10=0
  omega

/-- An actual phase0 tail4 cap accepts every reached terminal7/8 prefix.
The complete preceding prefix is retained in the exact leftPrefix image. -/
theorem phase0_prefix_shape (t z : Nat) (P : List Nat)
    (ht : t%6=0) (hz0 : 7≤z) (hz1 : z≤8) (hP : ∀ v ∈ P,v≤18) :
    evenPrefix t (P++[z]) [1,14,14,1,10,9,11] 4=
      V3NeutralChannel.Recharge.leftPrefix t P z++[z+5] := by
  have hc := low_le t P hP
  have hp : lowCarry t (P++[z])=0 := by
    simp only [lowCarry,norm_append,norm_cons,norm_nil]
    change (z+lowCarry t P)/10=0
    omega
  have hf : exitLow t ([1,14,14,1,10,9,11]++[4])=0 :=
    (phase0_data t ht).2.1
  have hd : (z+1)/10=0 := by omega
  have hm : (z+1)%10=z+1 := by omega
  have hz : z/10=0 := by omega
  have hlen : ((norm 10 P (mwcU 10 (B t) (U t))).1++[(z+lowCarry t P)%10]).length=
      ((norm 10 (U t).reverse (norm 10 P.reverse 0).2).1.headD 0::
        (norm 10 P.reverse 0).1.reverse).length := by simp [norm_length,Nat.add_comm]
  unfold evenPrefix
  rw [hf,hp]
  simp only [Nat.sub_zero,Nat.reduceSub,Nat.add_zero,Nat.reduceMod,
    List.reverse_append,norm_append,norm_cons,norm_nil,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,hd,hm]
  change List.zipWith (·+·)
    (((norm 10 P (mwcU 10 (B t) (U t))).1++[(z+lowCarry t P)%10])++[4])
    (((norm 10 (U t).reverse (norm 10 P.reverse 0).2).1.headD 0::
      (norm 10 P.reverse 0).1.reverse)++[z+1])=_
  rw [List.zipWith_append hlen]
  have he : 4+(z+1)=z+5 := by omega
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left,he,
    V3NeutralChannel.Recharge.leftPrefix,hz,lowCarry]

theorem second_shape (t : Nat) (A : List Nat)
    (ht : t%6=4) (hA : ∀ z ∈ A,z≤18) :
    secondPrefix t A=
      V3NeutralChannel.Recharge.leftPrefix (t+2) (firstStem t A) (firstLast t A)++
        [firstLast t A+5] := by
  unfold secondPrefix
  rw [first_shape t A ht hA]
  exact phase0_prefix_shape (t+2) (firstLast t A) (firstStem t A) (by omega)
    (first_last_bounds t A).1 (first_last_bounds t A).2 (odd_bound _ _ _)

theorem second_exit_one (t : Nat) (A : List Nat)
    (ht : t%6=4) (hA : ∀ z ∈ A,z≤18) :
    lowCarry (t+3) (secondPrefix t A)=1 := by
  have hz := first_last_bounds t A
  have hc := low_le (t+3)
    (V3NeutralChannel.Recharge.leftPrefix (t+2) (firstStem t A) (firstLast t A))
    (V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _)
  rw [second_shape t A ht hA]
  simp only [lowCarry,norm_append,norm_cons,norm_nil]
  change (firstLast t A+5+lowCarry (t+3)
    (V3NeutralChannel.Recharge.leftPrefix (t+2) (firstStem t A) (firstLast t A)))/10=1
  omega

private theorem terminal_odd_exit (t u z : Nat) (P : List Nat)
    (hz0 : 12≤z) (hz1 : z≤13) (hP : ∀ v ∈ P,v≤18) :
    lowCarry u (leftOdd t (P++[z]) 1)=0 := by
  have hc := low_le t P hP
  have hd : (z+1)/10=1 := by omega
  have hshape : leftOdd t (P++[z]) 1=
      leftOdd t P 1++[(z+lowCarry t P)%10+(z+1)%10] := by
    unfold leftOdd
    simp only [norm_append,norm_cons,norm_nil,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.singleton_append,List.reverse_reverse,
      List.reverse_cons,hd]
    rw [List.zipWith_append (by simp [norm_length])]
    simp only [List.zipWith_cons_cons,List.zipWith_nil_left]
    rfl
  have hs := low_le u (leftOdd t P 1) (odd_bound _ _ _)
  have hv : (z+lowCarry t P)%10+(z+1)%10≤8 := by omega
  rw [hshape]
  simp only [lowCarry,norm_append,norm_cons,norm_nil]
  change ((z+lowCarry t P)%10+(z+1)%10+lowCarry u (leftOdd t P 1))/10=0
  omega

theorem third_exit_zero (t : Nat) (A : List Nat)
    (ht : t%6=4) (hA : ∀ z ∈ A,z≤18) :
    lowCarry (t+4) (thirdPrefix t A)=0 := by
  have hz := first_last_bounds t A
  unfold thirdPrefix
  rw [second_shape t A ht hA]
  exact terminal_odd_exit (t+3) (t+4) (firstLast t A+5) _
    (by omega) (by omega) (V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _)

private theorem first_bound (t : Nat) (A : List Nat) :
    ∀ z ∈ firstPrefix t A,z≤18 := odd_bound _ _ _

private theorem second_bound (t : Nat) (A : List Nat)
    (ht : t%6=4) (hA : ∀ z ∈ A,z≤18) :
    ∀ z ∈ secondPrefix t A,z≤18 := by
  rw [second_shape t A ht hA]
  apply append_bound _ _ (V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _)
  have hz := first_last_bounds t A
  intro z h
  simp only [List.mem_singleton] at h
  omega

def startWord (t q : Nat) (A : List Nat) : List Nat :=
  correlated (middle t (A++[14])) (q+1) absorbedCap

def word12 (t q : Nat) (A : List Nat) : List Nat :=
  correlated (firstPrefix t A) (q+1) afterAbsorbed

def word13 (t q : Nat) (A : List Nat) : List Nat :=
  correlated (secondPrefix t A) q cap13

def word14 (t q : Nat) (A : List Nat) : List Nat :=
  correlated (thirdPrefix t A) q cap14

/-- Actual odd phase11 edge from the phase10 absorption target. -/
theorem first_edge (t q : Nat) (A : List Nat)
    (ht : t%6=4) (hA : ∀ z ∈ A,z≤18)
    (hleft : leftPort (t+1) (norm 10 (middle t (A++[14])).reverse 1).2=U (t+2)) :
    mwNextJ 10 (B (t+1)) (U (t+1)) (startWord t q A) (V (t+1)) (C (t+1))=
      U (t+2)++(word12 t q A++V (t+2)) ∧
    mwedgeOK 10 (trimEdge (t+1) 1 (startWord t q A) (word12 t q A))=true := by
  have hd := actual_after_absorption (t+1) (by omega)
  have hr : rightCarry (t+1)=0 := by
    have hm : (t+1)%6=5 := by omega
    simp [rightCarry,hm]
  have hp := V3LateRefill.Absorption.middle_terminal_fourteen t A ht hA
  have hP : ∀ z ∈ middle t (A++[14]),z≤18 :=
    V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _
  have hR := V3LateRefill.RightRefund.bounds.2.2.1
  have hraw := odd_raw_correlated (t+1) (q+1) (middle t (A++[14])) absorbedCap
    (by omega) hP hR (by simpa only [hr,Nat.sub_zero] using hp)
  have hs : mwNextJ 10 (B (t+1)) (U (t+1)) (startWord t q A) (V (t+1)) (C (t+1))=
      U (t+2)++(word12 t q A++V (t+2)) := by
    simpa only [startWord,word12,correlated,firstPrefix,advance,oddPrefix,
      hd.2.1,hd.2.2.1,hd.2.2.2,Nat.sub_zero,hleft,Nat.add_assoc,Nat.reduceAdd] using hraw
  have hJ : ∀ z ∈ startWord t q A,z≤18 := correlated_bound _ _ _ hP hR
  refine ⟨hs,(trim_edge_iff_junction (t+1) 1 _ _ hJ).mpr ?_⟩
  simpa only [rp_succ,rp_zero,List.append_nil,Nat.add_assoc,Nat.reduceAdd] using hs

/-- Complete even phase12 edge, with its actual prefix carry discharged
by the reached terminal7/8 class rather than a separately assigned bit. -/
theorem second_edge (t q : Nat) (A : List Nat)
    (ht : t%6=4) (hA : ∀ z ∈ A,z≤18) :
    mwNextJ 10 (B (t+2)) (U (t+2)) (word12 t q A) (V (t+2)) (C (t+2))=
      U (t+3)++(word13 t q A++V (t+3)) ∧
    mwedgeOK 10 (trimEdge (t+2) 1 (word12 t q A) (word13 t q A))=true := by
  have hd := phase0_data (t+2) (by omega)
  have hr : rightCarry (t+2)=1 := by
    have hm : (t+2)%6=0 := by omega
    simp [rightCarry,hm]
  have hp := first_exit_zero t A ht hA
  have hP := first_bound t A
  have hR : ∀ z ∈ [1,14,14,1,10,9,11]++[4],z≤18 :=
    V3LateRefill.RightRefund.bounds.2.2.2
  have hn : capNext (t+2) ([1,14,14,1,10,9,11]++[4])=cap13 := hd.2.2.1
  have hv : capPort (t+2) ([1,14,14,1,10,9,11]++[4])=V ((t+2)+1) := hd.2.2.2
  have hraw := even_raw_correlated (t+2) q (firstPrefix t A) [1,14,14,1,10,9,11] 4
    (by omega) hP hR (by simpa only [hr,Nat.sub_self] using hp)
  rw [hn,hv] at hraw
  have hs : mwNextJ 10 (B (t+2)) (U (t+2)) (word12 t q A) (V (t+2)) (C (t+2))=
      U (t+3)++(word13 t q A++V (t+3)) := by
    simpa only [word12,word13,correlated,secondPrefix,afterAbsorbed,
      Nat.add_assoc,Nat.reduceAdd] using hraw
  have hJ : ∀ z ∈ word12 t q A,z≤18 :=
    correlated_bound _ _ _ hP V3LateRefill.RightRefund.bounds.2.2.2
  refine ⟨hs,(trim_edge_iff_junction (t+2) 1 _ _ hJ).mpr ?_⟩
  simpa only [rp_succ,rp_zero,List.append_nil,Nat.add_assoc,Nat.reduceAdd] using hs

/-- Actual odd phase13 edge. Its low carry is supplied by the same
complete phase12 output; the physical LEFT port remains explicit. -/
theorem third_edge (t q : Nat) (A : List Nat)
    (ht : t%6=4) (hA : ∀ z ∈ A,z≤18)
    (hleft : leftPort (t+3) (norm 10 (secondPrefix t A).reverse 1).2=U (t+4)) :
    mwNextJ 10 (B (t+3)) (U (t+3)) (word13 t q A) (V (t+3)) (C (t+3))=
      U (t+4)++(word14 t q A++V (t+4)) ∧
    mwedgeOK 10 (trimEdge (t+3) 1 (word13 t q A) (word14 t q A))=true := by
  have hd := phase1_data (t+3) (by omega)
  have hr : rightCarry (t+3)=0 := by
    have hm : (t+3)%6=1 := by omega
    simp [rightCarry,hm]
  have hp := second_exit_one t A ht hA
  have hP := second_bound t A ht hA
  have hR := V3LateRefill.RightRun.bounds.1
  have hraw := odd_raw_correlated (t+3) q (secondPrefix t A) cap13
    (by omega) hP hR (by simpa only [hr,Nat.sub_zero] using hp)
  have hs : mwNextJ 10 (B (t+3)) (U (t+3)) (word13 t q A) (V (t+3)) (C (t+3))=
      U (t+4)++(word14 t q A++V (t+4)) := by
    simpa only [word13,word14,correlated,thirdPrefix,oddPrefix,
      hd.2.1,hd.2.2.1,hd.2.2.2,Nat.sub_zero,hleft,Nat.add_assoc,Nat.reduceAdd] using hraw
  have hJ : ∀ z ∈ word13 t q A,z≤18 := correlated_bound _ _ _ hP hR
  refine ⟨hs,(trim_edge_iff_junction (t+3) 1 _ _ hJ).mpr ?_⟩
  simpa only [rp_succ,rp_zero,List.append_nil,Nat.add_assoc,Nat.reduceAdd] using hs

/-- Three consecutive original accepted edges on the same complete words.
The remaining physical source carries are now determined, including the
phase14 actual opposition. No later absorption or returning cycle follows. -/
theorem three_edges (t q : Nat) (A : List Nat)
    (ht : t%6=4) (hA : ∀ z ∈ A,z≤18)
    (hleft1 : leftPort (t+1) (norm 10 (middle t (A++[14])).reverse 1).2=U (t+2))
    (hleft3 : leftPort (t+3) (norm 10 (secondPrefix t A).reverse 1).2=U (t+4)) :
    mwedgeOK 10 (trimEdge (t+1) 1 (startWord t q A) (word12 t q A))=true ∧
    mwedgeOK 10 (trimEdge (t+2) 1 (word12 t q A) (word13 t q A))=true ∧
    mwedgeOK 10 (trimEdge (t+3) 1 (word13 t q A) (word14 t q A))=true ∧
    lowCarry (t+4) (thirdPrefix t A)=0 ∧
    lowCarry (t+4) (thirdPrefix t A++dual cap14)+highCarry (t+4) cap14=1 := by
  have hp := third_exit_zero t A ht hA
  have hr : rightCarry (t+4)=1 := by
    have hm : (t+4)%6=2 := by omega
    simp [rightCarry,hm]
  have hop := actual_opposition (t+4) (thirdPrefix t A) cap14
    V3LateRefill.RightRun.bounds.2.1 (by simpa only [hr,Nat.sub_self] using hp)
  exact ⟨(first_edge t q A ht hA hleft1).2,(second_edge t q A ht hA).2,
    (third_edge t q A ht hA hleft3).2,hp,hop⟩

#print axioms first_shape
#print axioms first_exit_zero
#print axioms phase0_prefix_shape
#print axioms second_shape
#print axioms second_exit_one
#print axioms third_exit_zero
#print axioms first_edge
#print axioms second_edge
#print axioms third_edge
#print axioms three_edges
end V3LateRefill.Continuation
