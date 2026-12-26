import P196.UniformSixRelaxationProbe.EvenSeventeenTwelveLowOneTurn

/-! Query20 residual-cycle prefix: a same-stencil depth-four branch exclusion.
Original saved result f20b451c19f0d25133f85f75f9ae397b8e3739f0.
This uses only the first eight observed coefficients and first seven inlets
of the recorded twelve-row word. No terminal inlet, hidden periodicity,
chosen support witness, graph search, or realization is assumed.
SOURCE02: expose already derived depth-two and middle case facts for the next
symbolic lemma; preserve the original endpoint as a direct corollary.
SOURCE ONLY: original native verification has not been performed. -/
namespace UniformSixRelaxationProbe.Query20PrefixDepthFour
open EvenSeventeenTwelveLowOneTurn (Rules)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def PrefixValues (A : Nat → Nat → Nat) : Prop :=
  A 0 1 = 17 ∧ A 1 1 = 8 ∧ A 2 1 = 17 ∧ A 3 1 = 8 ∧
  A 4 1 = 17 ∧ A 5 1 = 12 ∧ A 6 1 = 5 ∧ A 7 1 = 9

def PrefixInlets (L : Nat → Nat → Nat) : Prop :=
  L 0 1 = 0 ∧ L 1 1 = 1 ∧ L 2 1 = 0 ∧ L 3 1 = 0 ∧
  L 4 1 = 0 ∧ L 5 1 = 0 ∧ L 6 1 = 1

private theorem high_small (a b q : Nat) (ha : a ≤ 8) (hb : b ≤ 1)
    (he : q = (a+b)/10) : q = 0 := by omega

private theorem high_large (a b q : Nat) (ha : 10 ≤ a) (hau : a ≤ 18)
    (hb : b ≤ 1) (he : q = (a+b)/10) : q = 1 := by omega

private theorem from17 (v k out : Nat) (hk : k ≤ 1)
    (hl : 0 = (v+k)/10) (he : out = 7+(v+1)%10)
    (hout : out = 8 ∨ out = 12) : v+8 = out := by
  rcases hout with h | h <;> omega

private theorem odd10zero (v k : Nat) (hv : v ≤ 18) (hk : k ≤ 1)
    (hl : 1 = (v+k)/10) (he : 0 = (v+k)%10+v%10) :
    v = 10 ∧ k = 0 := by omega

private theorem odd00four (v k : Nat) (hk : k ≤ 1)
    (hl : 0 = (v+k)/10) (he : 4 = (v+k)%10+v%10) :
    v = 2 ∧ k = 0 := by omega

private theorem even5nine (v k : Nat) (hv : v ≤ 18) (hk : k ≤ 1)
    (hl : 1 = (v+k)/10) (he : 9 = 6+v%10) : v = 13 := by omega

private theorem odd01thirteen (v k : Nat) (hk : k ≤ 1)
    (hl : 0 = (v+k)/10) (he : 13 = (v+k)%10+(v+1)%10) :
    v = 6 ∧ k = 0 := by
  by_cases h : v = 9
  · omega
  · omega

private theorem ten_split (v k j : Nat) (hv : v ≤ 18)
    (hk : k ≤ 1) (hj : j ≤ 1) (hl : k = (v+j)/10)
    (he : 10 = k%10+v%10) : v = 9 ∧ k = 1 ∧ j = 1 := by omega

private theorem two_split (v k j base : Nat) (hv : v ≤ 18)
    (hk : k ≤ 1) (hj : j ≤ 1) (hb : base ≤ 4)
    (hl : k = (v+j)/10) (he : base+2 = (base+k)%10+v%10) :
    (v = 2 ∧ k = 0) ∨ (v = 11 ∧ k = 1) := by
  have hc : k = 0 ∨ k = 1 := by omega
  rcases hc with hc | hc <;> omega

private theorem odd00_pair (v k out : Nat) (hk : k ≤ 1)
    (hl : 0 = (v+k)/10) (he : out = (v+k)%10+v%10)
    (hout : out = 2 ∨ out = 11) : v = 1 ∨ v = 5 := by
  rcases hout with h | h <;> omega

private theorem odd01_pair (v k out : Nat) (hk : k ≤ 1)
    (hl : 0 = (v+k)/10) (he : out = (v+k)%10+(v+1)%10)
    (hout : out = 2 ∨ out = 11) :
    (v = 0 ∧ k = 1 ∧ out = 2) ∨
    (v = 5 ∧ k = 0 ∧ out = 11) := by
  rcases hout with h | h <;> omega

private theorem next_depth (v k out : Nat) (hv : v ≤ 18) (hk : k ≤ 1)
    (hl : 1 = (v+k)/10) (he : out = v%10)
    (hout : out = 0 ∨ out = 5) :
    (out = 0 ∧ v = 10) ∨ (out = 5 ∧ v = 15) := by
  rcases hout with h | h <;> omega

private theorem row_one_four_bound (k n h out : Nat) (hk : k ≤ 1)
    (he : out = (10+k)%10+(n+h)%10) : out ≤ 10 := by omega

private theorem odd_four_cases (v k out : Nat) (hv : v ≤ 10)
    (hk : k ≤ 1) (hl : 1 = (v+k)/10)
    (he : out = (v+k)%10+v%10) : out = 9 ∨ out ≤ 1 := by
  have hc : v = 9 ∨ v = 10 := by omega
  rcases hc with hc | hc <;> omega

private theorem reject_first_branch (k n out : Nat) (hk : k ≤ 1)
    (hn : n = 9 ∨ n ≤ 1) (ho : out = 1 ∨ out = 5)
    (he : out = (2+k)%10+n%10) : False := by
  rcases hn with hn | hn <;> rcases ho with ho | ho <;> omega

/-- The first-layer zero-depth-three branch cannot extend through the same
depth-four low/high equations. This is a forced local prefix, not an
exclusion of the entire Query20 cycle. -/
theorem prefix_data (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : PrefixValues A) (inlets : PrefixInlets L) :
    (A 0 3 = 9 ∧ L 0 3 = 1 ∧ A 0 4 = 15 ∧
      A 1 3 = 5 ∧ L 1 3 = 0 ∧ A 2 3 = 11 ∧ L 2 2 = 1) ∧
    (A 0 2=0 ∧ A 1 2=10 ∧ A 2 2=0 ∧ A 3 2=2 ∧
      A 4 2=4 ∧ A 5 2=6 ∧ A 6 2=13 ∧ L 1 2=0 ∧ L 3 2=0 ∧
      L 5 2=0 ∧ (A 3 3=1 ∨ A 3 3=5) ∧ (A 4 3=2 ∨ A 4 3=11)) := by
  rcases values with ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩
  rcases inlets with ⟨l0,l1,l2,l3,l4,l5,l6⟩
  have h01 : H 0 1 = 1 :=
    high_large 17 (H 0 0) (H 0 1) (by decide) (by decide)
      (r.bounds 0 (by decide) 0).2.2
      (by simpa only [a0] using (show H 0 1=(A 0 1+H 0 0)/10 from r.high 0 (by decide) 1 (by decide) (by decide)))
  have h11 : H 1 1 = 0 :=
    high_small 8 (H 1 0) (H 1 1) (by decide)
      (r.bounds 1 (by decide) 0).2.2
      (by simpa only [a1] using (show H 1 1=(A 1 1+H 1 0)/10 from r.high 1 (by decide) 1 (by decide) (by decide)))
  have h21 : H 2 1 = 1 :=
    high_large 17 (H 2 0) (H 2 1) (by decide) (by decide)
      (r.bounds 2 (by decide) 0).2.2
      (by simpa only [a2] using (show H 2 1=(A 2 1+H 2 0)/10 from r.high 2 (by decide) 1 (by decide) (by decide)))
  have h31 : H 3 1 = 0 :=
    high_small 8 (H 3 0) (H 3 1) (by decide)
      (r.bounds 3 (by decide) 0).2.2
      (by simpa only [a3] using (show H 3 1=(A 3 1+H 3 0)/10 from r.high 3 (by decide) 1 (by decide) (by decide)))
  have h41 : H 4 1 = 1 :=
    high_large 17 (H 4 0) (H 4 1) (by decide) (by decide)
      (r.bounds 4 (by decide) 0).2.2
      (by simpa only [a4] using (show H 4 1=(A 4 1+H 4 0)/10 from r.high 4 (by decide) 1 (by decide) (by decide)))
  have h51 : H 5 1 = 1 :=
    high_large 12 (H 5 0) (H 5 1) (by decide) (by decide)
      (r.bounds 5 (by decide) 0).2.2
      (by simpa only [a5] using (show H 5 1=(A 5 1+H 5 0)/10 from r.high 5 (by decide) 1 (by decide) (by decide)))
  have h61 : H 6 1 = 0 :=
    high_small 5 (H 6 0) (H 6 1) (by decide)
      (r.bounds 6 (by decide) 0).2.2
      (by simpa only [a6] using (show H 6 1=(A 6 1+H 6 0)/10 from r.high 6 (by decide) 1 (by decide) (by decide)))
  have b0' := from17 (A 0 2) (L 0 2) 8 (r.bounds 0 (by decide) 2).2.1
    (by simpa only [l0] using (show L 0 1=(A 0 2+L 0 2)/10 from r.low 0 (by decide) 1 (by decide) (by decide)))
    (by simpa only [a0,a1,l0,h01] using (show A 1 1=(A 0 1+L 0 1)%10+(A 0 2+H 0 1)%10 from r.even 0 (by decide) (by decide) 1 (by decide) (by decide)))
    (Or.inl rfl)
  have b0 : A 0 2=0 := by omega
  have b2' := from17 (A 2 2) (L 2 2) 8 (r.bounds 2 (by decide) 2).2.1
    (by simpa only [l2] using (show L 2 1=(A 2 2+L 2 2)/10 from r.low 2 (by decide) 1 (by decide) (by decide)))
    (by simpa only [a2,a3,l2,h21] using (show A 3 1=(A 2 1+L 2 1)%10+(A 2 2+H 2 1)%10 from r.even 2 (by decide) (by decide) 1 (by decide) (by decide)))
    (Or.inl rfl)
  have b2 : A 2 2=0 := by omega
  have b4' := from17 (A 4 2) (L 4 2) 12 (r.bounds 4 (by decide) 2).2.1
    (by simpa only [l4] using (show L 4 1=(A 4 2+L 4 2)/10 from r.low 4 (by decide) 1 (by decide) (by decide)))
    (by simpa only [a4,a5,l4,h41] using (show A 5 1=(A 4 1+L 4 1)%10+(A 4 2+H 4 1)%10 from r.even 4 (by decide) (by decide) 1 (by decide) (by decide)))
    (Or.inr rfl)
  have b4 : A 4 2=4 := by omega
  have b6 : A 6 2=13 :=
    even5nine (A 6 2) (L 6 2) (r.bounds 6 (by decide) 2).1 (r.bounds 6 (by decide) 2).2.1
      (by simpa only [l6] using (show L 6 1=(A 6 2+L 6 2)/10 from r.low 6 (by decide) 1 (by decide) (by decide)))
      (by simpa only [a6,a7,l6,h61,Nat.add_zero] using (show A 7 1=(A 6 1+L 6 1)%10+(A 6 2+H 6 1)%10 from r.even 6 (by decide) (by decide) 1 (by decide) (by decide)))
  obtain ⟨b1,k1⟩ := odd10zero (A 1 2) (L 1 2)
    (r.bounds 1 (by decide) 2).1 (r.bounds 1 (by decide) 2).2.1
    (by simpa only [l1] using (show L 1 1=(A 1 2+L 1 2)/10 from r.low 1 (by decide) 1 (by decide) (by decide)))
    (by simpa only [b2,h11,Nat.add_zero] using (show A 2 2=(A 1 2+L 1 2)%10+(A 1 2+H 1 1)%10 from r.odd 1 (by decide) (by decide) 2 (by decide) (by decide)))
  obtain ⟨b3,k3⟩ := odd00four (A 3 2) (L 3 2) (r.bounds 3 (by decide) 2).2.1
    (by simpa only [l3] using (show L 3 1=(A 3 2+L 3 2)/10 from r.low 3 (by decide) 1 (by decide) (by decide)))
    (by simpa only [b4,h31,Nat.add_zero] using (show A 4 2=(A 3 2+L 3 2)%10+(A 3 2+H 3 1)%10 from r.odd 3 (by decide) (by decide) 2 (by decide) (by decide)))
  obtain ⟨b5,k5⟩ := odd01thirteen (A 5 2) (L 5 2) (r.bounds 5 (by decide) 2).2.1
    (by simpa only [l5] using (show L 5 1=(A 5 2+L 5 2)/10 from r.low 5 (by decide) 1 (by decide) (by decide)))
    (by simpa only [b6,h51] using (show A 6 2=(A 5 2+L 5 2)%10+(A 5 2+H 5 1)%10 from r.odd 5 (by decide) (by decide) 2 (by decide) (by decide)))
  have h02 : H 0 2=0 :=
    high_small 0 (H 0 1) (H 0 2) (by decide) (r.bounds 0 (by decide) 1).2.2
      (by simpa only [b0] using (show H 0 2=(A 0 2+H 0 1)/10 from r.high 0 (by decide) 2 (by decide) (by decide)))
  have h12 : H 1 2=1 :=
    high_large 10 (H 1 1) (H 1 2) (by decide) (by decide) (r.bounds 1 (by decide) 1).2.2
      (by simpa only [b1] using (show H 1 2=(A 1 2+H 1 1)/10 from r.high 1 (by decide) 2 (by decide) (by decide)))
  have h22 : H 2 2=0 :=
    high_small 0 (H 2 1) (H 2 2) (by decide) (r.bounds 2 (by decide) 1).2.2
      (by simpa only [b2] using (show H 2 2=(A 2 2+H 2 1)/10 from r.high 2 (by decide) 2 (by decide) (by decide)))
  have h32 : H 3 2=0 :=
    high_small 2 (H 3 1) (H 3 2) (by decide) (r.bounds 3 (by decide) 1).2.2
      (by simpa only [b3] using (show H 3 2=(A 3 2+H 3 1)/10 from r.high 3 (by decide) 2 (by decide) (by decide)))
  have h42 : H 4 2=0 :=
    high_small 4 (H 4 1) (H 4 2) (by decide) (r.bounds 4 (by decide) 1).2.2
      (by simpa only [b4] using (show H 4 2=(A 4 2+H 4 1)/10 from r.high 4 (by decide) 2 (by decide) (by decide)))
  obtain ⟨c0,_k0,j0⟩ := ten_split (A 0 3) (L 0 2) (L 0 3)
    (r.bounds 0 (by decide) 3).1 (r.bounds 0 (by decide) 2).2.1 (r.bounds 0 (by decide) 3).2.1
    (show L 0 2=(A 0 3+L 0 3)/10 from r.low 0 (by decide) 2 (by decide) (by decide))
    (by simpa only [b0,b1,h02,Nat.zero_add,Nat.add_zero] using (show A 1 2=(A 0 2+L 0 2)%10+(A 0 3+H 0 2)%10 from r.even 0 (by decide) (by decide) 2 (by decide) (by decide)))
  have h03 : H 0 3=0 := by
    have eq := (show H 0 3=(A 0 3+H 0 2)/10 from r.high 0 (by decide) 3 (by decide) (by decide))
    rw [c0,h02] at eq
    exact eq
  have pair2 := two_split (A 2 3) (L 2 2) (L 2 3) 0
    (r.bounds 2 (by decide) 3).1 (r.bounds 2 (by decide) 2).2.1 (r.bounds 2 (by decide) 3).2.1 (by decide)
    (show L 2 2=(A 2 3+L 2 3)/10 from r.low 2 (by decide) 2 (by decide) (by decide))
    (by simpa only [b2,b3,h22,Nat.add_zero] using (show A 3 2=(A 2 2+L 2 2)%10+(A 2 3+H 2 2)%10 from r.even 2 (by decide) (by decide) 2 (by decide) (by decide)))
  have pair4 := two_split (A 4 3) (L 4 2) (L 4 3) 4
    (r.bounds 4 (by decide) 3).1 (r.bounds 4 (by decide) 2).2.1 (r.bounds 4 (by decide) 3).2.1 (by decide)
    (show L 4 2=(A 4 3+L 4 3)/10 from r.low 4 (by decide) 2 (by decide) (by decide))
    (by simpa only [b4,b5,h42,Nat.add_zero] using (show A 5 2=(A 4 2+L 4 2)%10+(A 4 3+H 4 2)%10 from r.even 4 (by decide) (by decide) 2 (by decide) (by decide)))
  have c2cases : A 2 3=2 ∨ A 2 3=11 :=
    pair2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have c4cases : A 4 3=2 ∨ A 4 3=11 :=
    pair4.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have c3cases := odd00_pair (A 3 3) (L 3 3) (A 4 3)
    (r.bounds 3 (by decide) 3).2.1
    (by simpa only [k3] using (show L 3 2=(A 3 3+L 3 3)/10 from r.low 3 (by decide) 2 (by decide) (by decide)))
    (by simpa only [h32,Nat.add_zero] using (show A 4 3=(A 3 3+L 3 3)%10+(A 3 3+H 3 2)%10 from r.odd 3 (by decide) (by decide) 3 (by decide) (by decide)))
    c4cases
  have branch := odd01_pair (A 1 3) (L 1 3) (A 2 3)
    (r.bounds 1 (by decide) 3).2.1
    (by simpa only [k1] using (show L 1 2=(A 1 3+L 1 3)/10 from r.low 1 (by decide) 2 (by decide) (by decide)))
    (by simpa only [h12] using (show A 2 3=(A 1 3+L 1 3)%10+(A 1 3+H 1 2)%10 from r.odd 1 (by decide) (by decide) 3 (by decide) (by decide)))
    c2cases
  have c1cases : A 1 3=0 ∨ A 1 3=5 :=
    branch.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have d0cases := next_depth (A 0 4) (L 0 4) (A 1 3)
    (r.bounds 0 (by decide) 4).1 (r.bounds 0 (by decide) 4).2.1
    (by simpa only [j0] using (show L 0 3=(A 0 4+L 0 4)/10 from r.low 0 (by decide) 3 (by decide) (by decide)))
    (by simpa only [c0,j0,h03,Nat.add_zero,Nat.zero_add] using (show A 1 3=(A 0 3+L 0 3)%10+(A 0 4+H 0 3)%10 from r.even 0 (by decide) (by decide) 3 (by decide) (by decide)))
    c1cases
  rcases branch with ⟨c1,j1,c2⟩ | ⟨c1,j1,c2⟩
  · exfalso
    have d0 : A 0 4=10 := by
      rcases d0cases with h | h
      · exact h.2
      · omega
    have h13 : H 1 3=0 :=
      high_small 0 (H 1 2) (H 1 3) (by decide) (r.bounds 1 (by decide) 2).2.2
        (by simpa only [c1] using (show H 1 3=(A 1 3+H 1 2)/10 from r.high 1 (by decide) 3 (by decide) (by decide)))
    have h23 : H 2 3=0 :=
      high_small 2 (H 2 2) (H 2 3) (by decide) (r.bounds 2 (by decide) 2).2.2
        (by simpa only [c2] using (show H 2 3=(A 2 3+H 2 2)/10 from r.high 2 (by decide) 3 (by decide) (by decide)))
    have d1bound := row_one_four_bound (L 0 4) (A 0 5) (H 0 4) (A 1 4)
      (r.bounds 0 (by decide) 4).2.1
      (by simpa only [d0] using (show A 1 4=(A 0 4+L 0 4)%10+(A 0 5+H 0 4)%10 from r.even 0 (by decide) (by decide) 4 (by decide) (by decide)))
    have d2cases := odd_four_cases (A 1 4) (L 1 4) (A 2 4)
      d1bound (r.bounds 1 (by decide) 4).2.1
      (by simpa only [j1] using (show L 1 3=(A 1 4+L 1 4)/10 from r.low 1 (by decide) 3 (by decide) (by decide)))
      (by simpa only [h13,Nat.add_zero] using (show A 2 4=(A 1 4+L 1 4)%10+(A 1 4+H 1 3)%10 from r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)))
    exact reject_first_branch (L 2 3) (A 2 4) (A 3 3)
      (r.bounds 2 (by decide) 3).2.1 d2cases c3cases
      (by simpa only [c2,h23,Nat.add_zero] using (show A 3 3=(A 2 3+L 2 3)%10+(A 2 4+H 2 3)%10 from r.even 2 (by decide) (by decide) 3 (by decide) (by decide)))
  · have d0 : A 0 4=15 := by
      rcases d0cases with h | h
      · omega
      · exact h.2
    have k2 : L 2 2=1 := by
      rcases pair2 with h | h
      · omega
      · exact h.2
    exact ⟨⟨c0,j0,d0,c1,j1,c2,k2⟩,⟨b0,b1,b2,b3,b4,b5,b6,k1,k3,k5,c3cases,c4cases⟩⟩

/-- The original SOURCE01 statement, with no additional premise. -/
theorem forced_prefix_depth_four (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (values : PrefixValues A) (inlets : PrefixInlets L) :
    A 0 3 = 9 ∧ L 0 3 = 1 ∧ A 0 4 = 15 ∧
    A 1 3 = 5 ∧ L 1 3 = 0 ∧ A 2 3 = 11 ∧ L 2 2 = 1 :=
  (prefix_data A L H r values inlets).1

end UniformSixRelaxationProbe.Query20PrefixDepthFour
