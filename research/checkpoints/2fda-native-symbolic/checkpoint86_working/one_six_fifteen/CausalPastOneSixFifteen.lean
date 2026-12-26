import P196.Agent105NumericDecoder.Agent105DecoderTarget9df76b

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-!
A correlated fourth-coefficient restriction for every genuine decimal image.
The prior PrefixObstruction source already gives the inverse alternatives
5 or14 after output coefficients1,6. This source uses the next actual pair
coefficient15 to force the following delayed high digit to zero, so the
fourth output coefficient is at most9.

No finite query or orbit membership premise is substituted for the actual
canonical predecessor. This is a source-only draft outside frozen gates.
-/

namespace P196.CausalPastOneSixFifteen
open DecimalDigits Lychrel196 FoldedDecimal

private theorem outer_scalar (q c a y : Nat)
    (hq : 0 < q) (hqb : q ≤ 18)
    (hl : 10*c=q) (hh : y+10=q+a) :
    q=10 ∧ c=1 ∧ y=a := by
  omega

private theorem next_scalar (q c a b x y : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hy : y ≤ 9)
    (h6 : x+a=6) (hl : x+10*c=q+1) (hh : y+10*a=q+b) :
    (q=5 ∧ a=0 ∧ c=0) ∨ (q=14 ∧ a=1 ∧ c=1) := by
  have hac : a=0 ∨ a=1 := by omega
  rcases hac with rfl | rfl
  · left
    omega
  · right
    omega

private theorem delay_scalar (q1 q2 c2 c3 a b c x y z : Nat)
    (hs : (q1=5 ∧ a=0 ∧ c2=0) ∨ (q1=14 ∧ a=1 ∧ c2=1))
    (hq2 : q2 ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1) (hx : x ≤ 9)
    (h15 : x+y=15) (hl : x+10*c3=q2+c2)
    (hh1 : y+10*a=q1+b) (hh2 : z+10*b=q2+c) : z=0 := by
  rcases hs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> omega

/-- A genuine image whose first three full folded coefficients are1,6,15
has fourth coefficient at most9. The bound is uniform over widths and over
all canonical digit decompositions of the folded profile. -/
theorem actual_image_fourth_coefficient_bound
    (Y n : Nat) (e d : Nat → Nat) (W L : Nat)
    (hY : Canonical Y e W) (hn : Canonical n d L)
    (hstep : step n = Y) (hwidth : 4 < W)
    (h0 : columnSum e W 0 = 1)
    (h1 : columnSum e W 1 = 6)
    (h2 : columnSum e W 2 = 15) :
    columnSum e W 3 ≤ 9 := by
  have houter : e 0 + e (W-1) = 1 := by
    simpa only [columnSum, reflected, Nat.sub_zero] using h0
  have hlead : 0 < e (W-1) := hY.2.2.1
  have he0 : e 0 = 0 := by omega
  have heLast : e (W-1) = 1 := by omega
  have hLpos : 0 < L := hn.1
  obtain ⟨top, hw, hp⟩ :=
    Agent105DecoderTarget9df76b.canonical_predecessor_payload
      Y n e d W L hY hn hstep
  let q := columnSum d L
  have hqpos : 0 < q 0 := hp.1.2.1
  have hqBound : ∀ i, i < L → q i ≤ 18 := hp.1.2.2.1
  have hcBound : ∀ i, i ≤ L → carry q i ≤ 1 :=
    DecimalDigits.carry_bounded q L hqBound
  have hc0 : carry q 0 = 0 := rfl
  have ho0 : output q 0 = 0 := (hp.2.1 0 hLpos).trans he0
  have hs0 : q (L-1) = q 0 := by
    simpa only [Nat.sub_zero] using (hp.1.2.2.2.1 0 hLpos).symm
  rcases hw with ⟨hsame,hz⟩ | ⟨hover,hone,_⟩
  · exfalso
    have htop : carry q L = 0 := hp.2.2.trans hz
    have heTop : e (L-1) = 1 := by simpa only [hsame] using heLast
    have hoTop : output q (L-1) = 1 :=
      (hp.2.1 (L-1) (by omega)).trans heTop
    have el := DecimalDigits.column_equation q 0
    have er := DecimalDigits.column_equation q (L-1)
    rw [ho0, hc0] at el
    rw [hoTop, hs0, show (L-1)+1=L by omega, htop] at er
    omega
  · have hsize : 4 ≤ L := by omega
    have hi1 : 1 < L := by omega
    have hi2 : 2 < L := by omega
    have hi3 : 3 < L := by omega
    have htop : carry q L = 1 := hp.2.2.trans hone
    have hs1 : q (L-2) = q 1 := by
      have hs : q 1 = q (L-1-1) := hp.1.2.2.2.1 1 hi1
      simpa only [show L-1-1=L-2 by omega] using hs.symm
    have hs2 : q (L-3) = q 2 := by
      have hs : q 2 = q (L-1-2) := hp.1.2.2.2.1 2 hi2
      simpa only [show L-1-2=L-3 by omega] using hs.symm
    have el0 : 10*carry q 1 = q 0 := by
      have h := DecimalDigits.column_equation q 0
      simpa only [ho0, hc0, Nat.zero_add, Nat.add_zero] using h
    have er0 : output q (L-1)+10 = q 0+carry q (L-1) := by
      have h := DecimalDigits.column_equation q (L-1)
      simpa only [show (L-1)+1=L by omega, htop, hs0, Nat.mul_one] using h
    have hfirst := outer_scalar (q 0) (carry q 1) (carry q (L-1))
      (output q (L-1)) hqpos (hqBound 0 hLpos) el0 er0
    have hc1 : carry q 1 = 1 := hfirst.2.1
    have hdelay0 : output q (L-1) = carry q (L-1) := hfirst.2.2
    have hpair1 : output q 1 + output q (L-1) = 6 := by
      calc
        output q 1 + output q (L-1) = e 1 + e (L-1) :=
          congrArg₂ Nat.add (hp.2.1 1 hi1) (hp.2.1 (L-1) (by omega))
        _ = 6 := by
          have h : e 1 + e (W-1-1) = 6 := h1
          simpa only [show W-1-1=L-1 by omega] using h
    have hpair1' : output q 1 + carry q (L-1) = 6 := by
      simpa only [hdelay0] using hpair1
    have el1 : output q 1 + 10*carry q 2 = q 1+1 := by
      simpa only [hc1] using DecimalDigits.column_equation q 1
    have er1 : output q (L-2)+10*carry q (L-1) =
        q 1+carry q (L-2) := by
      have h := DecimalDigits.column_equation q (L-2)
      simpa only [show (L-2)+1=L-1 by omega, hs1] using h
    have hsplit := next_scalar (q 1) (carry q 2) (carry q (L-1))
      (carry q (L-2)) (output q 1) (output q (L-2))
      (hcBound (L-1) (by omega)) (hcBound (L-2) (by omega))
      (DecimalDigits.output_bounded q (L-2)) hpair1' el1 er1
    have hpair2 : output q 2 + output q (L-2) = 15 := by
      calc
        output q 2 + output q (L-2) = e 2 + e (L-2) :=
          congrArg₂ Nat.add (hp.2.1 2 hi2) (hp.2.1 (L-2) (by omega))
        _ = 15 := by
          have h : e 2 + e (W-1-2) = 15 := h2
          simpa only [show W-1-2=L-2 by omega] using h
    have el2 : output q 2+10*carry q 3 = q 2+carry q 2 :=
      DecimalDigits.column_equation q 2
    have er2 : output q (L-3)+10*carry q (L-2) =
        q 2+carry q (L-3) := by
      have h := DecimalDigits.column_equation q (L-3)
      simpa only [show (L-3)+1=L-2 by omega, hs2] using h
    have hdelay2 := delay_scalar (q 1) (q 2) (carry q 2) (carry q 3)
      (carry q (L-1)) (carry q (L-2)) (carry q (L-3))
      (output q 2) (output q (L-2)) (output q (L-3)) hsplit
      (hqBound 2 hi2) (hcBound (L-2) (by omega))
      (hcBound (L-3) (by omega)) (DecimalDigits.output_bounded q 2)
      hpair2 el2 er1 er2
    have heDelay : e (L-3) = 0 :=
      (hp.2.1 (L-3) (by omega)).symm.trans hdelay2
    change e 3 + e (W-1-3) ≤ 9
    rw [show W-1-3=L-3 by omega, heDelay, Nat.add_zero]
    calc
      e 3 = output q 3 := (hp.2.1 3 hi3).symm
      _ ≤ 9 := DecimalDigits.output_bounded q 3

#print axioms actual_image_fourth_coefficient_bound

end P196.CausalPastOneSixFifteen
