import P196.CausalPastOneSixFifteen

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-!
A uniform restriction after two genuine predecessors: full folded prefix
2,13,11 forces the fourth coefficient to be zero. In particular the
four-past family's prefix2,13,11,14 is impossible after two actual steps.
The statement covers every canonical digit realization.
Source-only until strict compilation, object replay and axiom audit.
-/

namespace P196.CausalPastTwoThirteen
open DecimalDigits Lychrel196 FoldedDecimal

private theorem outer_scalar (q c a x y : Nat)
    (ha : a ≤ 1) (hl : x+10*c=q) (hh : y=q+a)
    (hp : x+y=2) : q=1 ∧ c=0 ∧ a=0 := by
  omega

private theorem thirteen_scalar (q c a x y : Nat)
    (ha : a ≤ 1) (hy : y ≤ 9)
    (hl : x+10*c=q) (hh : y=q+a) (hp : x+y=13) :
    q=6 ∧ c=0 ∧ a=1 := by
  omega

private theorem eleven_scalar (q c a x y : Nat)
    (hc : c ≤ 1) (ha : a ≤ 1) (hx : x ≤ 9)
    (hl : x+10*c=q) (hh : y+10=q+a) (hp : x+y=11) :
    q=15 ∧ c=1 ∧ a=1 := by
  omega

private theorem zero_pair_scalar (q c a x y : Nat)
    (hq : q ≤ 9) (ha : a ≤ 1) (hx : x ≤ 9)
    (hl : x+10*c=q+1) (hh : y+10=q+a) :
    x=0 ∧ y=0 := by
  omega

private theorem overflow_prefix_impossible (q c a x y z : Nat)
    (hc : c ≤ 1) (ha : a ≤ 1) (hx : x+1=2)
    (hl : x+10*c=q) (hh : y+10=q+a)
    (hz : z ≤ 9) (hp : z+y=13) : False := by
  omega

/-- Actual folded prefix2,13,11 forces a same-width predecessor with
prefix1,6,15 and correlated low/high carries at the next column. -/
theorem actual_predecessor_first_three
    (Y n : Nat) (e d : Nat → Nat) (W L : Nat)
    (hY : Canonical Y e W) (hn : Canonical n d L)
    (hstep : step n = Y) (hwidth : 4 < W)
    (h0 : columnSum e W 0 = 2)
    (h1 : columnSum e W 1 = 13)
    (h2 : columnSum e W 2 = 11) :
    W=L ∧ columnSum d L 0=1 ∧ columnSum d L 1=6 ∧
      columnSum d L 2=15 ∧ carry (columnSum d L) 3=1 ∧
      carry (columnSum d L) (L-3)=1 := by
  have hLpos : 0 < L := hn.1
  obtain ⟨top,hw,hp⟩ :=
    Agent105DecoderTarget9df76b.canonical_predecessor_payload
      Y n e d W L hY hn hstep
  let q := columnSum d L
  have hqBound : ∀ i, i < L → q i ≤ 18 := hp.1.2.2.1
  have hcBound : ∀ i, i ≤ L → carry q i ≤ 1 :=
    DecimalDigits.carry_bounded q L hqBound
  have hc0 : carry q 0 = 0 := rfl
  have hsym (i : Nat) (hi : i < L) : q (L-1-i)=q i :=
    (hp.1.2.2.2.1 i hi).symm
  have high_eq (i : Nat) (hi : i < L) :
      output q (L-1-i)+10*carry q (L-i) =
        q i+carry q (L-1-i) := by
    have h := DecimalDigits.column_equation q (L-1-i)
    rw [show (L-1-i)+1=L-i by omega, hsym i hi] at h
    exact h
  have el0 : output q 0+10*carry q 1=q 0 := by
    simpa only [hc0, Nat.add_zero] using DecimalDigits.column_equation q 0
  change W=L ∧ q 0=1 ∧ q 1=6 ∧ q 2=15 ∧
    carry q 3=1 ∧ carry q (L-3)=1
  rcases hw with ⟨hsame,hzero⟩ | ⟨hover,hone,hlead⟩
  · have hsize : 4 < L := by omega
    have htop : carry q L=0 := hp.2.2.trans hzero
    have pair_eq (i : Nat) (hi : i < L) :
        output q i+output q (L-1-i)=columnSum e W i := by
      rw [hsame]
      change output q i+output q (L-1-i)=e i+e (L-1-i)
      exact congrArg₂ Nat.add (hp.2.1 i hi)
        (hp.2.1 (L-1-i) (by omega))
    have er0 : output q (L-1)=q 0+carry q (L-1) := by
      simpa only [Nat.sub_zero, htop, Nat.mul_zero, Nat.add_zero]
        using high_eq 0 hLpos
    have ep0 : output q 0+output q (L-1)=2 := by
      simpa only [Nat.sub_zero] using (pair_eq 0 hLpos).trans h0
    have hfirst := outer_scalar (q 0) (carry q 1) (carry q (L-1))
      (output q 0) (output q (L-1))
      (hcBound (L-1) (by omega)) el0 er0 ep0
    have el1 : output q 1+10*carry q 2=q 1 := by
      simpa only [hfirst.2.1, Nat.add_zero]
        using DecimalDigits.column_equation q 1
    have er1 : output q (L-2)=q 1+carry q (L-2) := by
      simpa only [show L-1-1=L-2 by omega, hfirst.2.2,
        Nat.mul_zero, Nat.add_zero] using high_eq 1 (by omega)
    have ep1 : output q 1+output q (L-2)=13 := by
      simpa only [show L-1-1=L-2 by omega]
        using (pair_eq 1 (by omega)).trans h1
    have hsecond := thirteen_scalar (q 1) (carry q 2) (carry q (L-2))
      (output q 1) (output q (L-2))
      (hcBound (L-2) (by omega)) (DecimalDigits.output_bounded q (L-2))
      el1 er1 ep1
    have el2 : output q 2+10*carry q 3=q 2 := by
      simpa only [hsecond.2.1, Nat.add_zero]
        using DecimalDigits.column_equation q 2
    have er2 : output q (L-3)+10=q 2+carry q (L-3) := by
      simpa only [show L-1-2=L-3 by omega,
        hsecond.2.2, Nat.mul_one] using high_eq 2 (by omega)
    have ep2 : output q 2+output q (L-3)=11 := by
      simpa only [show L-1-2=L-3 by omega]
        using (pair_eq 2 (by omega)).trans h2
    have hthird := eleven_scalar (q 2) (carry q 3) (carry q (L-3))
      (output q 2) (output q (L-3))
      (hcBound 3 (by omega)) (hcBound (L-3) (by omega))
      (DecimalDigits.output_bounded q 2) el2 er2 ep2
    exact ⟨hsame,hfirst.1,hsecond.1,hthird.1,hthird.2.1,hthird.2.2⟩
  · exfalso
    have hsize : 4 ≤ L := by omega
    have htop : carry q L=1 := hp.2.2.trans hone
    have heTop : e (W-1)=1 := by
      simpa only [show W-1=L by omega] using hlead
    have ep0 : output q 0+1=2 := by
      have h : e 0+e (W-1)=2 := h0
      rw [heTop] at h
      rw [hp.2.1 0 hLpos]
      exact h
    have er0 : output q (L-1)+10=q 0+carry q (L-1) := by
      simpa only [Nat.sub_zero, htop, Nat.mul_one] using high_eq 0 hLpos
    have ep1 : output q 1+output q (L-1)=13 := by
      calc
        output q 1+output q (L-1)=e 1+e (L-1) :=
          congrArg₂ Nat.add (hp.2.1 1 (by omega)) (hp.2.1 (L-1) (by omega))
        _ = 13 := by
          have h : e 1+e (W-1-1)=13 := h1
          simpa only [show W-1-1=L-1 by omega] using h
    exact overflow_prefix_impossible (q 0) (carry q 1) (carry q (L-1))
      (output q 0) (output q (L-1)) (output q 1)
      (hcBound 1 (by omega)) (hcBound (L-1) (by omega))
      ep0 el0 er0 (DecimalDigits.output_bounded q 1) ep1

/-- After two genuine canonical steps, folded prefix2,13,11 forces
both fourth paired output digits to zero. -/
theorem two_step_image_fourth_coefficient_zero
    (Y n m : Nat) (e d f : Nat → Nat) (W L K : Nat)
    (hY : Canonical Y e W) (hn : Canonical n d L)
    (hm : Canonical m f K)
    (hnY : step n=Y) (hmn : step m=n) (hwidth : 4<W)
    (h0 : columnSum e W 0=2) (h1 : columnSum e W 1=13)
    (h2 : columnSum e W 2=11) :
    columnSum e W 3=0 := by
  obtain ⟨hW,hq0,hq1,hq2,hc3,hcHi⟩ :=
    actual_predecessor_first_three Y n e d W L
      hY hn hnY hwidth h0 h1 h2
  have hbound := CausalPastOneSixFifteen.actual_image_fourth_coefficient_bound
    n m d f L K hn hm hmn (by omega) hq0 hq1 hq2
  obtain ⟨_,_,hp⟩ :=
    Agent105DecoderTarget9df76b.canonical_predecessor_payload
      Y n e d W L hY hn hnY
  let q := columnSum d L
  have hsize : 4 < L := by omega
  have hc3' : carry q 3=1 := hc3
  have hcHi' : carry q (L-3)=1 := hcHi
  have hq3 : q 3 ≤ 9 := hbound
  have hqBound : ∀ i, i < L → q i ≤ 18 := hp.1.2.2.1
  have hcBound : ∀ i, i ≤ L → carry q i ≤ 1 :=
    DecimalDigits.carry_bounded q L hqBound
  have hs : q (L-4)=q 3 := by
    have h := (hp.1.2.2.2.1 3 (by omega)).symm
    simpa only [show L-1-3=L-4 by omega] using h
  have el : output q 3+10*carry q 4=q 3+1 := by
    simpa only [hc3'] using DecimalDigits.column_equation q 3
  have er : output q (L-4)+10=q 3+carry q (L-4) := by
    have h := DecimalDigits.column_equation q (L-4)
    rw [show (L-4)+1=L-3 by omega, hs, hcHi', Nat.mul_one] at h
    exact h
  have hz := zero_pair_scalar (q 3) (carry q 4) (carry q (L-4))
    (output q 3) (output q (L-4)) hq3
    (hcBound (L-4) (by omega)) (DecimalDigits.output_bounded q 3) el er
  change e 3+e (W-1-3)=0
  rw [show W-1-3=L-4 by omega]
  calc
    e 3+e (L-4)=output q 3+output q (L-4) :=
      congrArg₂ Nat.add (hp.2.1 3 (by omega)).symm
        (hp.2.1 (L-4) (by omega)).symm
    _ = 0 := by rw [hz.1,hz.2]

/-- In particular, prefix2,13,11 with any nonzero fourth coefficient
cannot occur after two genuine steps, for any digit realization. -/
theorem no_two_step_image_with_nonzero_fourth
    (Y n m : Nat) (e d f : Nat → Nat) (W L K : Nat)
    (hY : Canonical Y e W) (hn : Canonical n d L)
    (hm : Canonical m f K)
    (hnY : step n=Y) (hmn : step m=n) (hwidth : 4<W)
    (h0 : columnSum e W 0=2) (h1 : columnSum e W 1=13)
    (h2 : columnSum e W 2=11) (h3 : columnSum e W 3 ≠ 0) :
    False :=
  h3 (two_step_image_fourth_coefficient_zero Y n m e d f W L K
    hY hn hm hnY hmn hwidth h0 h1 h2)

#print axioms actual_predecessor_first_three
#print axioms two_step_image_fourth_coefficient_zero
#print axioms no_two_step_image_with_nonzero_fourth

end P196.CausalPastTwoThirteen
