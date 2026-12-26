import P196.Boundaries.V3Junctions.BackwardCompatibility.FixedZeroPrefixFailure

/-! The complementary actual inlet1 branch before the fifteen cap.
The shared normalization plumbing is imported from SecondBackwardCoefficient. -/
namespace V3BackwardCompatibility
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000





private theorem initial_transport (t : Nat) (J : Nat → List Nat) (A : List Nat) (d : Nat)
    (ht : t%6=1) (hstart : J 0=A++[d,15,6,4,11,4,5])
    (hb : ∀ i<10, ∀ x∈J i, x≤18)
    (hs : ∀ i<10, mwNextJ 10 (B (t+i)) (U (t+i)) (J i) (V (t+i)) (C (t+i)) =
      U (t+i+1)++(J (i+1)++V (t+i+1))) :
    ∃ A1 A2,
      let a := (norm 10 A (mwcU 10 (B t) (U t))).2
      let d1 := (d+a)%10+(d+1)%10
      let b := (norm 10 A1 (mwcU 10 (B (t+1)) (U (t+1)))).2
      let d2 := (d1+b)/10+(d1+1)%10
      d+a<10 ∧ a≤1 ∧ b≤1 ∧
      J 1=A1++[d1,10,13,9,2,9,10] ∧ J 2=A2++[d2,5,3,12,12,0] := by
  have hstart' : J 0=(A++[d])++[15,6,4,11,4,5] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hstart
  have hp := high_predecessor_ten_splices t J (A++[d]) 15 ht (by decide) hstart' hb hs
  have hdout : (norm 10 (A++[d]) (mwcU 10 (B t) (U t))).2=0 := by omega
  have hb0 : ∀ x∈A++[d,15,6,4,11,4,5], x≤18 := by simpa only [hstart] using hb 0 (by decide)
  let a := (norm 10 A (mwcU 10 (B t) (U t))).2
  have ha : a≤1 := prefix_carry_le t A [d,15,6,4,11,4,5] hb0
  have hout : (d+a)/10=0 := by simpa [a,norm_append,norm_cons] using hdout
  have hda : d+a<10 := by omega
  have hs0 : mwNextJ 10 (B t) (U t) (A++[d,15,6,4,11,4,5]) (V t) (C t)=U (t+1)++(J 1++V (t+1)) := by
    simpa only [hstart,Nat.add_zero] using hs 0 (by decide)
  let d1 := (d+a)%10+(d+1)%10
  obtain ⟨A1,h1⟩ := odd_d15641145 t A (J 1) d ht hb0 hout hs0
  change J 1=A1++[d1,10,13,9,2,9,10] at h1
  have hb1 : ∀ x∈A1++[d1,10,13,9,2,9,10], x≤18 := by simpa only [h1] using hb 1 (by decide)
  let b := (norm 10 A1 (mwcU 10 (B (t+1)) (U (t+1)))).2
  have hbb : b≤1 := prefix_carry_le (t+1) A1 [d1,10,13,9,2,9,10] hb1
  have hs1 := hs 1 (by decide)
  rw [h1] at hs1
  obtain ⟨A2,h2⟩ := even_d101392910 (t+1) A1 (J 2) d1 (by omega) hb1 hs1
  exact ⟨A1,A2,hda,ha,hbb,h1,h2⟩

private theorem one_branch_arithmetic (d a b f : Nat) (hd : d≤9)
    (ha : a≤1) (hb : b≤1) (hf : f≤1) (hin : d+a<10)
    (hout : (((d+a)%10+(d+1)%10+b)/10+((d+a)%10+(d+1)%10+1)%10+f)/10=1) :
    (d=3 ∧ a=1) ∨ d=8 := by
  have h : ∀ d : Fin 10, ∀ a b f : Fin 2, d.val+a.val<10 →
    (((d.val+a.val)%10+(d.val+1)%10+b.val)/10+
      ((d.val+a.val)%10+(d.val+1)%10+1)%10+f.val)/10=1 →
    (d.val=3 ∧ a.val=1) ∨ d.val=8 := by decide +kernel
  exact h ⟨d,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨f,by omega⟩ hin hout

theorem predecessor_before_fifteen_one_branch (t : Nat) (J : Nat → List Nat)
    (A R : List Nat) (d : Nat) (ht : t%6=1)
    (hstart : J 0=A++[d,15,6,4,11,4,5])
    (hmid : J 2=R++[5,3,12,12,0])
    (hmidcarry : (norm 10 R (mwcU 10 (B (t+2)) (U (t+2)))).2=1)
    (hb : ∀ i<10, ∀ x∈J i, x≤18)
    (hs : ∀ i<10, mwNextJ 10 (B (t+i)) (U (t+i)) (J i) (V (t+i)) (C (t+i)) =
      U (t+i+1)++(J (i+1)++V (t+i+1))) :
    (d=3 ∧ (norm 10 A (mwcU 10 (B t) (U t))).2=1) ∨ d=8 := by
  obtain ⟨A1,A2,hda,ha,hb1,h1,h2⟩ := initial_transport t J A d ht hstart hb hs
  let a := (norm 10 A (mwcU 10 (B t) (U t))).2
  let d1 := (d+a)%10+(d+1)%10
  let b := (norm 10 A1 (mwcU 10 (B (t+1)) (U (t+1)))).2
  let d2 := (d1+b)/10+(d1+1)%10
  change J 2=A2++[d2,5,3,12,12,0] at h2
  have er : R=A2++[d2] := (List.append_left_inj [5,3,12,12,0]).mp (by
    rw [←hmid,h2]
    simp only [List.append_assoc,List.cons_append,List.nil_append])
  let f := (norm 10 A2 (mwcU 10 (B (t+2)) (U (t+2)))).2
  have hf : f≤1 := prefix_carry_le (t+2) A2 [d2,5,3,12,12,0]
    (by simpa only [h2] using hb 2 (by decide))
  rw [er] at hmidcarry
  have hout : (d2+f)/10=1 := by simpa [f,norm_append,norm_cons] using hmidcarry
  exact one_branch_arithmetic d a b f (by omega) ha hb1 hf hda hout

/-- Both actual phase3 inlet possibilities are covered. With this fixed earlier
prefix and cap15, ten full splices force predecessor8. No chain is constructed. -/
theorem fixed_before_fifteen_forced_eight (J : Nat → List Nat) (d : Nat)
    (hstart : J 0=(U 1).take 17++[d,15,6,4,11,4,5])
    (hb : ∀ i<10, ∀ x∈J i, x≤18)
    (hs : ∀ i<10, mwNextJ 10 (B (1+i)) (U (1+i)) (J i) (V (1+i)) (C (1+i)) =
      U (1+i+1)++(J (i+1)++V (1+i+1))) : d=8 := by
  obtain ⟨A1,A2,hda,ha,hb1,h1,h2⟩ := initial_transport 1 J ((U 1).take 17) d (by decide) hstart hb hs
  let a := (norm 10 ((U 1).take 17) (mwcU 10 (B 1) (U 1))).2
  let d1 := (d+a)%10+(d+1)%10
  let b := (norm 10 A1 (mwcU 10 (B 2) (U 2))).2
  let d2 := (d1+b)/10+(d1+1)%10
  let R := A2++[d2]
  have hmid : J 2=R++[5,3,12,12,0] := by
    simpa only [R,List.append_assoc,List.cons_append,List.nil_append] using h2
  have hc : (norm 10 R (mwcU 10 (B 3) (U 3))).2≤1 := prefix_carry_le 3 R [5,3,12,12,0]
    (by simpa only [hmid] using hb 2 (by decide))
  rcases (by omega : (norm 10 R (mwcU 10 (B 3) (U 3))).2=0 ∨
    (norm 10 R (mwcU 10 (B 3) (U 3))).2=1) with hc0 | hc1
  · exact False.elim (fixed_before_fifteen_zero_no_ten_splices J R d hstart hmid hc0 hb hs)
  · have hp := predecessor_before_fifteen_one_branch 1 J ((U 1).take 17) R d
      (by decide) hstart hmid hc1 hb hs
    have hin : (norm 10 ((U 1).take 17) (mwcU 10 (B 1) (U 1))).2=0 := by decide +kernel
    rw [hin] at hp
    omega

#print axioms predecessor_before_fifteen_one_branch
#print axioms fixed_before_fifteen_forced_eight
end V3BackwardCompatibility

