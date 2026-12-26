import P196.UniformSixRelaxationProbe.Query22C0HighPairContinuation

/-! Necessary continuation for the three middle C0 pairs, on the SAME arrays.
The common row laws and post cases are imported through the visibility-only
HighPairContinuation SOURCE02 API. The existing scalar classifications are
reused unchanged. No depth-eleven Boundary or hidden periodicity is assumed.
For the middle-three branch, L 14 9 remains unconstrained. -/
namespace UniformSixRelaxationProbe.Query22C0MiddlePairContinuation
open Query22ThirdObservedLapTenthRules
open Query22C0HighPairContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem initial_two (y e v b : Nat) (p : InitialCases y e v)
    (eq : 4=y+9*b) : y=4 ∧ e=0 ∧ v=8 ∧ b=0 := by
  rcases p with h | h | h | h <;> omega

private theorem initial_three (y e v b : Nat) (p : InitialCases y e v)
    (eq : 6=y+9*b) : y=6 ∧ e=0 ∧ v=12 ∧ b=0 := by
  rcases p with h | h | h | h <;> omega

private theorem initial_four (y e v b : Nat) (p : InitialCases y e v)
    (eq : 8=y+9*b) : y=8 ∧ e=1 ∧ v=17 ∧ b=0 := by
  rcases p with h | h | h | h <;> omega

private theorem output_four (v b t : Nat) (p : TwelveCases v b t)
    (hv : v=12) : t=4 := by
  rcases p with hp | hp | hp | hp <;> omega

private theorem output_nine (v b t : Nat) (p : TwelveCases v b t)
    (hv : v=8 ∨ v=17) : t=9 := by
  rcases p with hp | hp | hp | hp <;> rcases hv with hv | hv <;> omega

private theorem decimal_band (n q : Nat) (eq : q=n/10) :
    10*q≤n ∧ n≤10*q+9 := by
  have split := Nat.mod_add_div n 10
  rw [← eq] at split
  have remainder : n%10<10 := Nat.mod_lt n (by decide)
  constructor <;> omega

private theorem small_high (a p q : Nat) (ha : a≤8) (hp : p≤1)
    (eq : q=(a+p)/10) : q=0 := by
  exact eq.trans (Nat.div_eq_of_lt (by omega))

private theorem large_high (a p q : Nat) (lo : 10≤a) (hi : a≤18) (hp : p≤1)
    (eq : q=(a+p)/10) : q=1 := by
  obtain ⟨lower,upper⟩ := decimal_band (a+p) q eq
  clear eq
  omega

private theorem even_small_lower (w b v h x : Nat) (small : w+b<10)
    (eq : x=(w+b)%10+(v+h)%10) : w≤x := by
  rw [Nat.mod_eq_of_lt small] at eq
  omega

private theorem post_zero_seven {A L : Nat → Nat → Nat}
    (p : PostZero A L) (seven : A 13 9=7) :
    L 13 9=0 ∧ A 14 9=14 ∧ A 15 8=4 := by
  rcases p with h | h
  · have impossible : (7 : Nat)=4 := seven.symm.trans h.1
    cases impossible
  · exact h.2

private theorem post_one_nine {A L : Nat → Nat → Nat}
    (p : PostOne A L) (nine : A 13 9=9) :
    L 13 9=0 ∧ A 14 9=9 ∧ L 14 9=1 ∧ A 15 8=9 := by
  rcases p with h | h | h
  · have impossible : (9 : Nat)=4 := nine.symm.trans h.1
    cases impossible
  · have impossible : (9 : Nat)=6 := nine.symm.trans h.1
    cases impossible
  · exact h.2

private theorem summand_le (p b : Nat) (h : p+b≤9) : p≤9 := by
  omega

/-- The unique retained arm for pair (3,0). There is no constraint on L 14 9. -/
def ThreeProfile (A L : Nat → Nat → Nat) : Prop :=
  A 11 10=6 ∧ L 11 10=1 ∧ A 12 10=13 ∧ L 12 9=1 ∧ A 13 9=7 ∧
  L 13 9=0 ∧ A 14 9=14 ∧ A 15 8=4

private theorem case_two {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (d : Common A L H)
    (az : A 9 10=2) (lf : L 9 10=0) : SixProfile A L := by
  have w : A 10 10=4 := by simpa only [az,lf] using d.tenth
  obtain ⟨_y,lowbit,v,_b⟩ := initial_two (A 11 9) (L 11 9) (A 12 9) (L 10 9)
    d.rows (by simpa only [w] using d.linear)
  have a138 : A 13 8=9 := output_nine _ _ _ d.twelve (Or.inl v)
  have h138 : H 13 8=1 := by simpa only [a138,d.high137] using d.high138
  have post : PostOne A L := array_post_one r d h138
  have h129 : H 12 9=0 := small_high 8 (H 12 8) (H 12 9) (by decide)
    (r.bounds 12 (by decide) 8).2.2 (by simpa only [v] using d.high129)
  have bit1010 : L 10 10≤1 := (r.bounds 10 (by decide) 10).2.1
  have lower : 4≤A 11 10 :=
    even_small_lower 4 (L 10 10) (A 10 11) (H 10 10) (A 11 10)
      (by omega) (by simpa only [w] using d.even1010)
  have xbound : 3≤A 11 10 := by omega
  have band : A 11 10+L 11 10≤9 :=
    (decimal_band (A 11 10+L 11 10) 0 (by simpa only [lowbit] using d.low119)).2
  obtain ⟨x,l,n,k,p⟩ := Query22C0HighPairScalar.high_six
    (A 11 10) (L 11 10) (A 12 10) (L 12 10) (L 12 9) (A 13 9)
    xbound (r.bounds 11 (by decide) 10).2.1 (r.bounds 12 (by decide) 10).2.1
    (r.bounds 12 (by decide) 9).2.1 (r.bounds 12 (by decide) 10).1 band
    (by simpa only [d.high119,Nat.add_zero] using d.odd1110) d.low129
    (by simpa only [v,h129,Nat.add_zero] using d.even129)
    (summand_le _ _ d.tail_small)
  obtain ⟨l139,a149,l149,a158⟩ := post_one_nine post p
  exact ⟨x,l,n,k,p,l139,a149,l149,a158⟩

private theorem case_three {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (d : Common A L H)
    (az : A 9 10=3) (lf : L 9 10=0) : ThreeProfile A L := by
  have w : A 10 10=6 := by simpa only [az,lf] using d.tenth
  obtain ⟨_y,lowbit,v,_b⟩ := initial_three (A 11 9) (L 11 9) (A 12 9) (L 10 9)
    d.rows (by simpa only [w] using d.linear)
  have a138 : A 13 8=4 := output_four _ _ _ d.twelve v
  have h138 : H 13 8=0 := by simpa only [a138,d.high137] using d.high138
  have post : PostZero A L := array_post_zero r d h138
  have allowed : A 13 9=4 ∨ A 13 9=7 := by
    rcases post with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have h129 : H 12 9=1 := large_high 12 (H 12 8) (H 12 9) (by decide) (by decide)
    (r.bounds 12 (by decide) 8).2.2 (by simpa only [v] using d.high129)
  have bit1010 : L 10 10≤1 := (r.bounds 10 (by decide) 10).2.1
  have lower : 6≤A 11 10 :=
    even_small_lower 6 (L 10 10) (A 10 11) (H 10 10) (A 11 10)
      (by omega) (by simpa only [w] using d.even1010)
  have xbound : 5≤A 11 10 := by omega
  have band : A 11 10+L 11 10≤9 :=
    (decimal_band (A 11 10+L 11 10) 0 (by simpa only [lowbit] using d.low119)).2
  have next := Query22C0HighPairScalar.high_seven
    (A 11 10) (L 11 10) (A 12 10) (L 12 10) (L 12 9) (A 13 9)
    xbound (r.bounds 11 (by decide) 10).2.1 (r.bounds 12 (by decide) 10).2.1
    (r.bounds 12 (by decide) 9).2.1 (r.bounds 12 (by decide) 10).1 band
    (by simpa only [d.high119,Nat.add_zero] using d.odd1110) d.low129
    (by simpa only [v,h129] using d.even129) allowed
  rcases next with ⟨x,_l,_n,_k,_p⟩ | ⟨x,l,n,k,p⟩
  · have impossible : (6 : Nat)≤5 := by simpa only [x] using lower
    omega
  · obtain ⟨l139,a149,a158⟩ := post_zero_seven post p
    exact ⟨x,l,n,k,p,l139,a149,a158⟩

private theorem case_four {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (d : Common A L H)
    (az : A 9 10=4) (lf : L 9 10=0) : EightProfile A L := by
  have w : A 10 10=8 := by simpa only [az,lf] using d.tenth
  obtain ⟨_y,lowbit,v,_b⟩ := initial_four (A 11 9) (L 11 9) (A 12 9) (L 10 9)
    d.rows (by simpa only [w] using d.linear)
  have a138 : A 13 8=9 := output_nine _ _ _ d.twelve (Or.inr v)
  have h138 : H 13 8=1 := by simpa only [a138,d.high137] using d.high138
  have post : PostOne A L := array_post_one r d h138
  have allowed : A 13 9=4 ∨ A 13 9=6 ∨ A 13 9=9 := by
    rcases post with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  have h129 : H 12 9=1 := large_high 17 (H 12 8) (H 12 9) (by decide) (by decide)
    (r.bounds 12 (by decide) 8).2.2 (by simpa only [v] using d.high129)
  have band : 10≤A 11 10+L 11 10 ∧ A 11 10+L 11 10≤19 :=
    decimal_band (A 11 10+L 11 10) 1 (by simpa only [lowbit] using d.low119)
  have next := Query22C0HighPairScalar.high_eight
    (A 11 10) (L 11 10) (A 12 10) (L 12 10) (L 12 9) (A 13 9)
    (r.bounds 11 (by decide) 10).1
    (r.bounds 11 (by decide) 10).2.1 (r.bounds 12 (by decide) 10).2.1
    (r.bounds 12 (by decide) 9).2.1 (r.bounds 12 (by decide) 10).1 band.1 band.2
    (by simpa only [d.high119,Nat.add_zero] using d.odd1110) d.low129
    (by simpa only [v,h129] using d.even129) allowed
  rcases next with ⟨x,l,n,k,p⟩ | ⟨x,l,n,k,p⟩
  · obtain ⟨l139,a149,l149,a158⟩ := post_one_nine post p
    exact Or.inl ⟨x,l,n,k,p,l139,a149,l149,a158⟩
  · obtain ⟨l139,a149,l149,a158⟩ := post_one_nine post p
    exact Or.inr ⟨x,l,n,k,p,l139,a149,l149,a158⟩

def MiddlePairCases (A L : Nat → Nat → Nat) : Prop :=
  (A 9 10=2 ∧ L 9 10=0) ∨ (A 9 10=3 ∧ L 9 10=0) ∨
  (A 9 10=4 ∧ L 9 10=0)

def MiddlePairProfile (A L : Nat → Nat → Nat) : Prop :=
  (A 9 10=2 ∧ L 9 10=0 ∧ SixProfile A L) ∨
  (A 9 10=3 ∧ L 9 10=0 ∧ ThreeProfile A L) ∨
  (A 9 10=4 ∧ L 9 10=0 ∧ EightProfile A L)

/-- The three middle C0 pairs merge into the retained high-pair profiles.
This is a necessary same-array implication, with every remaining arm retained. -/
theorem c0_middle_pair_continuation_core {A L H : Nat → Nat → Nat}
    (r : Rules A L H)
    (c0 : Query22TenthRightCarryZeroBoundary.RightCarryZeroProfile A L H)
    (restriction : Query22RightCarryZeroSeamRestriction.Profile A L H)
    (left : Query22LeftBoundaryRigidity.Profile
      (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d))
    (selected : MiddlePairCases A L) : MiddlePairProfile A L := by
  have d := common r c0 restriction left
  rcases selected with ⟨az,lf⟩ | ⟨az,lf⟩ | ⟨az,lf⟩
  · exact Or.inl ⟨az,lf,case_two r d az lf⟩
  · exact Or.inr (Or.inl ⟨az,lf,case_three r d az lf⟩)
  · exact Or.inr (Or.inr ⟨az,lf,case_four r d az lf⟩)

/-- Current and shifted observations provide the hypotheses on identical arrays. -/
theorem observed_c0_middle_pair_continuation {A L H : Nat → Nat → Nat}
    (r : Rules A L H) (values : Values A) (inlets : Inlets L)
    (zero : L 9 9=0) (selected : MiddlePairCases A L) : MiddlePairProfile A L := by
  have c0 := Query22TenthRightCarryZeroBoundary.observed_right_carry_zero_boundary
    r values inlets zero
  have restriction :=
    Query22RightCarryZeroSeamRestriction.observed_right_carry_zero_seam_restriction
      r values inlets zero
  have left := Query22LeftBoundaryRigidity.left_boundary_profile
    (fun i d => A (i+12) d) (fun i d => L (i+12) d) (fun i d => H (i+12) d)
    r.base.shifted.base values.2 inlets.2
  exact c0_middle_pair_continuation_core r c0 restriction left selected

#print axioms UniformSixRelaxationProbe.Query22C0MiddlePairContinuation.c0_middle_pair_continuation_core
#print axioms UniformSixRelaxationProbe.Query22C0MiddlePairContinuation.observed_c0_middle_pair_continuation
end UniformSixRelaxationProbe.Query22C0MiddlePairContinuation

