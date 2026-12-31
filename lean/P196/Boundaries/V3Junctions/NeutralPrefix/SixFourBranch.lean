import P196.Boundaries.V3Junctions.NeutralPrefix.TenSpliceCompatibility

/-! Exact coupled carry constraints for the literal construction's [6,4] branch. -/
namespace V3NeutralPrefix
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail V3NeutralRegeneration
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem prefix_carry_le (t : Nat) (A S : List Nat)
    (hJ : ∀ v ∈ A ++ S, v ≤ 18) :
    (norm 10 A (mwcU 10 (B t) (U t))).2 ≤ 1 := by
  apply norm_carry_le_one 10 (by decide) A _
  · intro v hv
    exact hJ v (by simp [hv])
  · exact (background_hyp t (A ++ S) hJ).cU_le

private theorem six_four_branch_arithmetic (p q r e f : Nat)
    (_hp : p ≤ 1) (hq : q ≤ 1) (hr : r ≤ 1)
    (h : (2+4*p+2*q+r=2 ∧ e=0) ∨
      (2+4*p+2*q+r=4 ∧ e=1 ∧ f=0) ∨ (2+4*p+2*q+r=6 ∧ e=1)) :
    r=0 ∧ p+q≤1 ∧ e=p+q ∧ (q=1 → f=0) := by omega

/-- Ten full original splices force the correlated carries in the [6,4] branch.
This explains why changing only the desired late carry need not repair a row. -/
theorem six_four_coupled_carries (t : Nat) (J : Nat → List Nat)
    (A : List Nat) (ht : t % 6 = 1)
    (hstart : J 0 = A ++ [6,4,11,4,5])
    (hin : (norm 10 (A ++ [6,4]) (mwcU 10 (B t) (U t))).2 = 0)
    (hb : ∀ i < 10, ∀ x ∈ J i, x ≤ 18)
    (hs : ∀ i < 10,
      mwNextJ 10 (B (t + i)) (U (t + i)) (J i) (V (t + i)) (C (t + i)) =
        U (t + i + 1) ++ (J (i + 1) ++ V (t + i + 1))) :
    ∃ A2 A4 A6 A7,
      let e0 := (norm 10 A (mwcU 10 (B t) (U t))).2
      let e2 := (norm 10 A2 (mwcU 10 (B (t+2)) (U (t+2)))).2
      J 2 = A2 ++ [2+e0,12,12,0] ∧
      J 4 = A4 ++ [10+2*e0+e2,10,6] ∧
      J 6 = A6 ++ [2+4*e0+2*e2,5] ∧
      J 7 = A7 ++ [2*(2+4*e0+2*e2)+(e0+e2),10] ∧
      (norm 10 A4 (mwcU 10 (B (t+4)) (U (t+4)))).2=0 ∧ e0+e2≤1 ∧
      (norm 10 A6 (mwcU 10 (B (t+6)) (U (t+6)))).2=e0+e2 ∧
      (e2=1 → (norm 10 A7 (mwcU 10 (B (t+7)) (U (t+7)))).2=0) := by
  obtain ⟨A1,A2,A3,A4,A5,A6,A7,h1,h2,h3,h4,h5,h6,h7,ha,hout0,hout1,hout2,hout4,hbranches⟩ :=
    neutral_ten_splice_compatibility t J A 6 4 ht hstart hin hb hs
  let e0 := (norm 10 A (mwcU 10 (B t) (U t))).2
  let b1 := (6+e0)%10+(6+4/9)%10
  let r := b1%10
  let e2 := (norm 10 A2 (mwcU 10 (B (t+2)) (U (t+2)))).2
  let r2 := (r+e2)%10+(r+1)%10
  let e3 := (norm 10 A3 (mwcU 10 (B (t+3)) (U (t+3)))).2
  let s := 5+(r2+e3)/10+r2%10
  let e4 := (norm 10 A4 (mwcU 10 (B (t+4)) (U (t+4)))).2
  let u := (s+e4)%10+(s+1)%10
  let e5 := (norm 10 A5 (mwcU 10 (B (t+5)) (U (t+5)))).2
  let v := 1+(u+e5)/10+u%10
  let e6 := (norm 10 A6 (mwcU 10 (B (t+6)) (U (t+6)))).2
  let e7 := (norm 10 A7 (mwcU 10 (B (t+7)) (U (t+7)))).2
  change J 2 = A2 ++ [r,12,12,0] at h2
  change J 3 = A3 ++ [r2,5,5,1] at h3
  change J 4 = A4 ++ [s,10,6] at h4
  change J 5 = A5 ++ [u,1,13] at h5
  change J 6 = A6 ++ [v,5] at h6
  change J 7 = A7 ++ [2*v+e6,10] at h7
  change (v=2 ∧ e6=0) ∨ (v=4 ∧ e6=1 ∧ e7=0) ∨ (v=6 ∧ e6=1) at hbranches
  have he0 : e0 ≤ 1 := prefix_carry_le t A [6,4,11,4,5]
    (by simpa only [hstart] using hb 0 (by decide))
  have he2 : e2 ≤ 1 := prefix_carry_le (t+2) A2 [r,12,12,0]
    (by simpa only [h2] using hb 2 (by decide))
  have he3 : e3 ≤ 1 := prefix_carry_le (t+3) A3 [r2,5,5,1]
    (by simpa only [h3] using hb 3 (by decide))
  have he4 : e4 ≤ 1 := prefix_carry_le (t+4) A4 [s,10,6]
    (by simpa only [h4] using hb 4 (by decide))
  have he5 : e5 ≤ 1 := prefix_carry_le (t+5) A5 [u,1,13]
    (by simpa only [h5] using hb 5 (by decide))
  have hb1 : b1 = 12+e0 := by dsimp [b1]; omega
  have hr : r = 2+e0 := by dsimp [r]; rw [hb1]; omega
  have hr2 : r2 = 5+2*e0+e2 := by dsimp [r2]; rw [hr]; omega
  have hsv : s = 10+2*e0+e2 := by
    change 5+(r2+e3)/10+r2%10=10+2*e0+e2
    rw [hr2]
    have hf : ∀ p q r : Fin 2,
      5+(5+2*p.val+q.val+r.val)/10+(5+2*p.val+q.val)%10=10+2*p.val+q.val := by decide +kernel
    exact hf ⟨e0,by omega⟩ ⟨e2,by omega⟩ ⟨e3,by omega⟩
  have hu : u = 1+4*e0+2*e2+e4 := by
    change (s+e4)%10+(s+1)%10=1+4*e0+2*e2+e4
    rw [hsv]
    have hf : ∀ p q r : Fin 2,
      (10+2*p.val+q.val+r.val)%10+(10+2*p.val+q.val+1)%10=1+4*p.val+2*q.val+r.val := by decide +kernel
    exact hf ⟨e0,by omega⟩ ⟨e2,by omega⟩ ⟨e4,by omega⟩
  have hv : v = 2+4*e0+2*e2+e4 := by
    change 1+(u+e5)/10+u%10=2+4*e0+2*e2+e4
    rw [hu]
    have hf : ∀ p q r z : Fin 2,
      1+(1+4*p.val+2*q.val+r.val+z.val)/10+(1+4*p.val+2*q.val+r.val)%10=2+4*p.val+2*q.val+r.val := by decide +kernel
    exact hf ⟨e0,by omega⟩ ⟨e2,by omega⟩ ⟨e4,by omega⟩ ⟨e5,by omega⟩
  obtain ⟨he40,he02,he6eq,he7eq⟩ := six_four_branch_arithmetic e0 e2 e4 e6 e7 he0 he2 he4
    (by simpa only [hv] using hbranches)
  refine ⟨A2,A4,A6,A7,?_,?_,?_,?_,he40,he02,he6eq,he7eq⟩
  · simpa only [hr] using h2
  · simpa only [hsv] using h4
  · simpa only [hv,he40,Nat.add_zero] using h6
  · simpa only [hv,he40,Nat.add_zero,he6eq] using h7

#print axioms six_four_coupled_carries
end V3NeutralPrefix
