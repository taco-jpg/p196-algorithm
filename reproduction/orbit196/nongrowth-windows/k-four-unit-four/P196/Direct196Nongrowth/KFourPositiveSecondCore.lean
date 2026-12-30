import P196.Foundations.LychrelDigitSums

/-!
Correlated physical ports in the positive-second complement of literal10000.
The old six-value incoming bound is an input to the incoming refinement.
No new orbit row, terminal guard, or positive-case impossibility is assumed.
-/
namespace Direct196Nongrowth.KFourPositiveSecondCore

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

def row1 (q : Nat → Nat) (L : Nat) : Nat → Nat := nextColumns q L
def row2 (q : Nat → Nat) (L : Nat) : Nat → Nat := nextColumns (row1 q L) L
def row3 (q : Nat → Nat) (L : Nat) : Nat → Nat := nextColumns (row2 q L) L

/-- Five families, with the indicated physical inlet bits still free.
Their complete binary expansion has thirteen possibilities. -/
def SecondPortCases (x a b c y z v l h : Nat) : Prop :=
  (x=1 ∧ a=0 ∧ b=0 ∧ y=2 ∧ z=4 ∧ l=0 ∧ h=0 ∧ v=8+c) ∨
  (x=2 ∧ a=0 ∧ b=1 ∧ c=1 ∧ y=4 ∧ z=9 ∧ l=0 ∧ h=1 ∧ v=9) ∨
  (x=2 ∧ a=1 ∧ y=5 ∧ z=10+b ∧ l=1 ∧ h=1 ∧ v=2*b+c) ∨
  (x=3 ∧ a=0 ∧ y=6 ∧ z=12+b ∧ l=1 ∧ h=1 ∧ v=4+2*b+c) ∨
  (x=3 ∧ a=1 ∧ b=0 ∧ y=7 ∧ z=14 ∧ l=1 ∧ h=1 ∧ v=8+c)

private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

private theorem scalar_second_cases (x a b c y z v l h : Nat)
    (hx : 1≤x) (hx3 : x≤3) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hy : y=2*x+a) (hz : z=2*y+b)
    (hl : l=z/10) (hh : h=(z+c)/10)
    (hv : v+10*(l+h)=2*z+c) (hv9 : v≤9) :
    SecondPortCases x a b c y z v l h := by
  have hxs : x=1 ∨ x=2 ∨ x=3 := by omega
  unfold SecondPortCases
  rcases hxs with rfl | rfl | rfl
  · have hl0 : l=0 := by omega
    have hh0 : h=0 := by omega
    have ha0 : a=0 := by omega
    have hb0 : b=0 := by omega
    exact Or.inl ⟨rfl, ha0, hb0, by omega, by omega, hl0, hh0, by omega⟩
  · rcases bit_cases a ha with rfl | rfl
    · have hl0 : l=0 := by omega
      have hh1 : h=1 := by omega
      have hb1 : b=1 := by omega
      have hc1 : c=1 := by omega
      exact Or.inr (Or.inl
        ⟨rfl, rfl, hb1, hc1, by omega, by omega, hl0, hh1, by omega⟩)
    · have hl1 : l=1 := by omega
      have hh1 : h=1 := by omega
      exact Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, by omega, by omega, hl1, hh1, by omega⟩))
  · rcases bit_cases a ha with rfl | rfl
    · have hl1 : l=1 := by omega
      have hh1 : h=1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, rfl, by omega, by omega, hl1, hh1, by omega⟩)))
    · have hl1 : l=1 := by omega
      have hh1 : h=1 := by omega
      have hb0 : b=0 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, rfl, hb0, by omega, by omega, hl1, hh1, by omega⟩)))

private theorem ng_admissible (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hz : carry q L=0) :
    Admissible L (nextColumns q L) := by
  simpa only [nextWidth, hz, if_true] using
    NormalizationBridge.admissible_next q L ha

/-- Every field is a carry or coefficient of the supplied literal rows. -/
structure DownstreamPorts (q : Nat → Nat) (L : Nat) : Prop where
  first_admissible : Admissible L (row1 q L)
  second_admissible : Admissible L (row2 q L)
  first_outer : row1 q L 0=2
  second_outer : row2 q L 0=4
  source_low1 : carry q 1=0
  source_low2 : carry q 2=0
  first_low1 : carry (row1 q L) 1=0
  first_low2 : carry (row1 q L) 2=0
  second_low1 : carry (row2 q L) 1=0
  source_reflected1 : carry q (L-1)=0
  first_reflected1 : carry (row1 q L) (L-1)=0
  source_reflected2_bound : carry q (L-2)≤1
  first_reflected2_bound : carry (row1 q L) (L-2)≤1
  second_reflected2_bound : carry (row2 q L) (L-2)≤1
  second_cases : SecondPortCases (q 1) (carry q (L-2))
    (carry (row1 q L) (L-2)) (carry (row2 q L) (L-2))
    (row1 q L 1) (row2 q L 1) (row3 q L 1)
    (carry (row2 q L) 2) (carry (row2 q L) (L-1))

/-- Refine the positive second cell using the next three true nongrowing
rows and the final low word. This does not reprove the old second bound. -/
theorem positive_second_downstream (q : Nat → Nat) (L : Nat)
    (hL : 3≤L) (ha : Admissible L q)
    (hc0 : carry q L=0) (hc1 : carry (row1 q L) L=0)
    (hc2 : carry (row2 q L) L=0) (h0 : q 0=1)
    (hx : 0<q 1) (hx3 : q 1≤3)
    (hfinal : ∀ i, i<L → row3 q L i≤9) : DownstreamPorts q L := by
  have ha1 : Admissible L (row1 q L) := ng_admissible q L ha hc0
  have ha2 : Admissible L (row2 q L) := ng_admissible (row1 q L) L ha1 hc1
  have haB := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hbB := carry_bounded (row1 q L) L ha1.2.2.1 (L-2) (by omega)
  have hcB := carry_bounded (row2 q L) L ha2.2.2.1 (L-2) (by omega)
  have idx : L-1-1=L-2 := by omega
  have qz : carry q 0=0 := rfl
  have ql1 : carry q 1=0 := by
    change (q 0+carry q 0)/10=0
    rw [h0, qz]
  have ql2 : carry q 2=0 := by
    change (q 1+carry q 1)/10=0
    rw [ql1]
    omega
  have qr := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  rw [idx] at qr
  have qr1 : carry q (L-1)=0 := by omega
  have eq0 := next_column_no_overflow q L 0 (by omega) ha.2.2.2.1 hc0
  simp only [Nat.zero_add, Nat.sub_zero, qz, ql1, hc0, qr1, h0,
    Nat.add_zero, Nat.mul_zero] at eq0
  have f0 : row1 q L 0=2 := by exact eq0
  have eq1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hc0
  simp only [Nat.reduceAdd, idx, ql1, ql2, qr1, Nat.add_zero,
    Nat.mul_zero] at eq1
  have f1 : row1 q L 1=2*q 1+carry q (L-2) := by exact eq1
  have f1B : row1 q L 1≤7 := by omega
  have fz : carry (row1 q L) 0=0 := rfl
  have fl1 : carry (row1 q L) 1=0 := by
    change (row1 q L 0+carry (row1 q L) 0)/10=0
    rw [f0, fz]
  have fl2 : carry (row1 q L) 2=0 := by
    change (row1 q L 1+carry (row1 q L) 1)/10=0
    rw [fl1]
    omega
  have fr := (folded_carry_transition (row1 q L) L 1 (by omega)
    ha1.2.2.2.1).2
  rw [idx] at fr
  have fr1 : carry (row1 q L) (L-1)=0 := by omega
  have feq0 := next_column_no_overflow (row1 q L) L 0 (by omega)
    ha1.2.2.2.1 hc1
  simp only [Nat.zero_add, Nat.sub_zero, fz, fl1, hc1, fr1, f0,
    Nat.add_zero, Nat.mul_zero] at feq0
  have r0 : row2 q L 0=4 := by exact feq0
  have feq1 := next_column_no_overflow (row1 q L) L 1 (by omega)
    ha1.2.2.2.1 hc1
  simp only [Nat.reduceAdd, idx, fl1, fl2, fr1, Nat.add_zero,
    Nat.mul_zero] at feq1
  have r1 : row2 q L 1=2*row1 q L 1+carry (row1 q L) (L-2) := by
    exact feq1
  have rz : carry (row2 q L) 0=0 := rfl
  have rl1 : carry (row2 q L) 1=0 := by
    change (row2 q L 0+carry (row2 q L) 0)/10=0
    rw [r0, rz]
  have rl2 : carry (row2 q L) 2=row2 q L 1/10 := by
    change (row2 q L 1+carry (row2 q L) 1)/10=row2 q L 1/10
    rw [rl1, Nat.add_zero]
  have rr := (folded_carry_transition (row2 q L) L 1 (by omega)
    ha2.2.2.2.1).2
  rw [idx] at rr
  have req1 := next_column_no_overflow (row2 q L) L 1 (by omega)
    ha2.2.2.2.1 hc2
  simp only [Nat.reduceAdd, idx, rl1, Nat.add_zero] at req1
  have hcases := scalar_second_cases (q 1) (carry q (L-2))
    (carry (row1 q L) (L-2)) (carry (row2 q L) (L-2))
    (row1 q L 1) (row2 q L 1) (row3 q L 1)
    (carry (row2 q L) 2) (carry (row2 q L) (L-1))
    (by omega) hx3 haB hbB hcB f1 r1 rl2 rr req1 (hfinal 1 (by omega))
  exact ⟨ha1, ha2, f0, r0, ql1, ql2, fl1, fl2, rl1,
    qr1, fr1, haB, hbB, hcB, hcases⟩

/-- The x=1 family forces the next postgrowth coefficient back into0..3.
The argument uses the same third-column physical joins and final low word. -/
theorem positive_one_next_small (q : Nat → Nat) (L : Nat)
    (hL : 3≤L) (ha : Admissible L q)
    (hc0 : carry q L=0) (hc1 : carry (row1 q L) L=0)
    (hc2 : carry (row2 q L) L=0) (h1 : q 1=1)
    (hp : DownstreamPorts q L)
    (hfinal : ∀ i, i<L → row3 q L i≤9) : q 2≤3 := by
  have hh := hp.second_cases
  simp only [SecondPortCases, h1] at hh
  have qa : carry q (L-2)=0 := by omega
  have fa : carry (row1 q L) (L-2)=0 := by omega
  have rlow : carry (row2 q L) 2=0 := by omega
  have qb := carry_bounded q L ha.2.2.1 (L-3) (by omega)
  have fb := carry_bounded (row1 q L) L hp.first_admissible.2.2.1
    (L-3) (by omega)
  have rb := carry_bounded (row2 q L) L hp.second_admissible.2.2.1
    (L-3) (by omega)
  have ri := carry_bounded (row2 q L) L hp.second_admissible.2.2.1 3 (by omega)
  have ro := hp.second_reflected2_bound
  have idx : L-1-2=L-3 := by omega
  have qr := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  rw [idx, qa] at qr
  have q2B : q 2≤9 := by omega
  have ql3 : carry q 3=0 := by
    change (q 2+carry q 2)/10=0
    rw [hp.source_low2]
    omega
  have eq2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hc0
  simp only [Nat.reduceAdd, idx, ql3, qa, hp.source_low2,
    Nat.add_zero, Nat.mul_zero] at eq2
  have f2 : row1 q L 2=2*q 2+carry q (L-3) := by exact eq2
  have fr := (folded_carry_transition (row1 q L) L 2 (by omega)
    hp.first_admissible.2.2.2.1).2
  rw [idx, fa] at fr
  have f2B : row1 q L 2≤9 := by omega
  have fl3 : carry (row1 q L) 3=0 := by
    change (row1 q L 2+carry (row1 q L) 2)/10=0
    rw [hp.first_low2]
    omega
  have feq2 := next_column_no_overflow (row1 q L) L 2 (by omega)
    hp.first_admissible.2.2.2.1 hc1
  simp only [Nat.reduceAdd, idx, fl3, fa, hp.first_low2,
    Nat.add_zero, Nat.mul_zero] at feq2
  have r2 : row2 q L 2=2*row1 q L 2+carry (row1 q L) (L-3) := by
    exact feq2
  have req2 := next_column_no_overflow (row2 q L) L 2 (by omega)
    hp.second_admissible.2.2.2.1 hc2
  simp only [Nat.reduceAdd, idx, rlow, Nat.add_zero] at req2
  have d2B := hfinal 2 (by omega)
  change row3 q L 2+10*(carry (row2 q L) 3+carry (row2 q L) (L-2))=
    2*row2 q L 2+carry (row2 q L) (L-3) at req2
  omega

/-- Correlation with the already retained six-value incoming domain.
The source-nine alternative keeps its forced reflected inlet1. -/
def IncomingPositive (x : Nat) (G : Nat → Nat) (W : Nat) : Prop :=
  carry G 1=1 ∧
  ((G 1+1=x ∧ carry G 2=0 ∧ carry G (W-1)=0) ∨
   (G 1=x+8 ∧ carry G 2=1 ∧ carry G (W-1)=1 ∧
     (x=1 → carry G (W-2)=1)))

theorem positive_second_incoming (G : Nat → Nat) (W x : Nat)
    (hW : 3≤W) (ha : Admissible W G) (h0 : G 0=10)
    (hg : carry G W=1)
    (hsix : G 1=0 ∨ G 1=1 ∨ G 1=2 ∨ G 1=9 ∨ G 1=10 ∨ G 1=11)
    (hx : 1≤x) (hx3 : x≤3) (he : nextColumns G W 1=x) :
    IncomingPositive x G W := by
  have l1 : carry G 1=1 := by
    change (G 0+0)/10=1
    rw [h0]
  have l2 : carry G 2=(G 1+1)/10 := by
    change (G 1+carry G 1)/10=(G 1+1)/10
    rw [l1]
  have bB := carry_bounded G W ha.2.2.1 (W-2) (by omega)
  have hB := carry_bounded G W ha.2.2.1 (W-1) (by omega)
  have high := (folded_carry_transition G W 1 (by omega) ha.2.2.2.1).2
  have idx : W-1-1=W-2 := by omega
  rw [idx] at high
  have cell := next_column_overflow_interior G W 1 (by omega)
    (by omega) ha.2.2.2.1 hg
  have topidx : W-1+1=W := by omega
  simp only [Nat.reduceAdd, Nat.reduceSub, topidx, h0, l1, hg, he] at cell
  refine ⟨l1, ?_⟩
  rcases hsix with h | h | h | h | h | h <;> rw [h] at l2 high cell <;>
    simp only [Nat.reduceAdd, Nat.reduceDiv] at l2 high cell <;> omega

/-- Under postgrowth second1, third-small propagates through the SAME
overflow. The source-nine wrap is retained rather than discarded. -/
theorem positive_one_incoming_third (G : Nat → Nat) (W : Nat)
    (hW : 3≤W) (ha : Admissible W G) (hg : carry G W=1)
    (hp : IncomingPositive 1 G W) (hthird : nextColumns G W 2≤3) :
    (G 1=0 ∧
      ((G 2≤3 ∧ carry G 3=0 ∧ carry G (W-2)=0) ∨
       (10≤G 2 ∧ G 2≤12 ∧ carry G 3=1 ∧ carry G (W-2)=1))) ∨
    (G 1=9 ∧ G 2=9+nextColumns G W 2 ∧ 9≤G 2 ∧ G 2≤12 ∧
      carry G 3=1 ∧ carry G (W-2)=1 ∧
      (G 2=9 → carry G (W-3)=1)) := by
  have gb := ha.2.2.1 2 (by omega)
  have lo := carry_bounded G W ha.2.2.1 3 (by omega)
  have hi := carry_bounded G W ha.2.2.1 (W-3) (by omega)
  have mid := carry_bounded G W ha.2.2.1 (W-2) (by omega)
  have low : carry G 3=(G 2+carry G 2)/10 := rfl
  have high := (folded_carry_transition G W 2 (by omega) ha.2.2.2.1).2
  have idx : W-1-2=W-3 := by omega
  rw [idx] at high
  have cell := next_column_overflow_interior G W 2 (by omega)
    (by omega) ha.2.2.2.1 hg
  have topidx : W-2+1=W-1 := by omega
  simp only [Nat.reduceAdd, Nat.reduceSub, topidx] at cell
  rcases hp.2 with h | h
  · have g1 : G 1=0 := by omega
    refine Or.inl ⟨g1, ?_⟩
    simp only [g1, h.2.1, h.2.2] at cell low
    by_cases hsmall : G 2≤9
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · have g1 : G 1=9 := by omega
    have gm : carry G (W-2)=1 := h.2.2.2 rfl
    rw [g1, h.2.1, h.2.2.1, gm] at cell
    rw [h.2.1] at low
    rw [gm] at high
    exact Or.inr ⟨g1, by omega, by omega, by omega, by omega, gm, by omega⟩

/-- This is the old predecessor domain, reproduced literally as a named
interface so the refinement cannot silently add a selected mode. -/
def PreviousDomain (B : Nat → Nat) (U : Nat) : Prop :=
  (carry B U=0 ∧ B 0=5 ∧ carry B (U-1)=0 ∧
    (B 1=0 ∨ B 1=1 ∨ B 1=4 ∨ B 1=5)) ∨
  (carry B U=1 ∧ B 0=9 ∧ carry B (U-1)=1 ∧
    (B 1=9 ∨ B 1=10 ∨ B 1=11 ∨ B 1=12))

def PreviousPositive (x : Nat) (B G : Nat → Nat) (U : Nat) : Prop :=
  (carry B U=0 ∧ B 0=5 ∧ carry B 1=0 ∧ carry B 2=0 ∧
    carry B (U-1)=0 ∧
    ((x=1 ∧ ((B 1=0 ∧ carry B (U-2)=0 ∧ G 1=0) ∨
             (B 1=4 ∧ carry B (U-2)=1 ∧ G 1=9))) ∨
     (x=2 ∧ ((B 1=0 ∧ carry B (U-2)=1 ∧ G 1=1) ∨
             (B 1=5 ∧ carry B (U-2)=0 ∧ G 1=10))) ∨
     (x=3 ∧ ((B 1=1 ∧ carry B (U-2)=0 ∧ G 1=2) ∨
             (B 1=5 ∧ carry B (U-2)=1 ∧ G 1=11))))) ∨
  (carry B U=1 ∧ B 0=9 ∧ carry B 1=0 ∧ carry B (U-1)=1 ∧
    ((x=1 ∧ ((B 1=10 ∧ G 1=0 ∧ carry B 2=1) ∨
             (B 1=9 ∧ G 1=9 ∧ carry B 2=0 ∧ carry B (U-2)=1))) ∨
     (x=2 ∧ B 1=11 ∧ G 1=1 ∧ carry B 2=1) ∨
     (x=3 ∧ B 1=12 ∧ G 1=2 ∧ carry B 2=1)))

private theorem scalar_previous_nongrowing (b r g x : Nat)
    (hs : b=0 ∨ b=1 ∨ b=4 ∨ b=5) (hr : r≤1)
    (hx : 1≤x) (hx3 : x≤3) (heq : g=2*b+r)
    (hin : g+1=x ∨ g=x+8) :
    (x=1 ∧ ((b=0 ∧ r=0 ∧ g=0) ∨ (b=4 ∧ r=1 ∧ g=9))) ∨
    (x=2 ∧ ((b=0 ∧ r=1 ∧ g=1) ∨ (b=5 ∧ r=0 ∧ g=10))) ∨
    (x=3 ∧ ((b=1 ∧ r=0 ∧ g=2) ∨ (b=5 ∧ r=1 ∧ g=11))) := by
  rcases hs with rfl | rfl | rfl | rfl
  · rcases bit_cases r hr with rfl | rfl
    · exact Or.inl ⟨by omega, Or.inl ⟨rfl, rfl, by omega⟩⟩
    · exact Or.inr (Or.inl ⟨by omega, Or.inl ⟨rfl, rfl, by omega⟩⟩)
  · rcases bit_cases r hr with rfl | rfl
    · exact Or.inr (Or.inr ⟨by omega, Or.inl ⟨rfl, rfl, by omega⟩⟩)
    · omega
  · rcases bit_cases r hr with rfl | rfl
    · omega
    · exact Or.inl ⟨by omega, Or.inr ⟨rfl, rfl, by omega⟩⟩
  · rcases bit_cases r hr with rfl | rfl
    · exact Or.inr (Or.inl ⟨by omega, Or.inr ⟨rfl, rfl, by omega⟩⟩)
    · exact Or.inr (Or.inr ⟨by omega, Or.inr ⟨rfl, rfl, by omega⟩⟩)

private theorem scalar_previous_growing (b r g l x : Nat)
    (hs : b=9 ∨ b=10 ∨ b=11 ∨ b=12) (hr : r≤1)
    (hx3 : x≤3) (hl : l=b/10) (hh : 1=(b+r)/10)
    (heq : g+10*(l+1)=b+10) (hin : g+1=x ∨ g=x+8) :
    (x=1 ∧ ((b=10 ∧ g=0 ∧ l=1) ∨ (b=9 ∧ g=9 ∧ l=0 ∧ r=1))) ∨
    (x=2 ∧ b=11 ∧ g=1 ∧ l=1) ∨
    (x=3 ∧ b=12 ∧ g=2 ∧ l=1) := by
  rcases hs with rfl | rfl | rfl | rfl
  · have hl0 : l=0 := by simpa only [Nat.reduceDiv] using hl
    have hr1 : r=1 := by omega
    exact Or.inl ⟨by omega, Or.inr ⟨rfl, by omega, hl0, hr1⟩⟩
  · have hl1 : l=1 := by simpa only [Nat.reduceDiv] using hl
    exact Or.inl ⟨by omega, Or.inl ⟨rfl, by omega, hl1⟩⟩
  · have hl1 : l=1 := by simpa only [Nat.reduceDiv] using hl
    exact Or.inr (Or.inl ⟨by omega, rfl, by omega, hl1⟩)
  · have hl1 : l=1 := by simpa only [Nat.reduceDiv] using hl
    exact Or.inr (Or.inr ⟨by omega, rfl, by omega, hl1⟩)

theorem positive_previous_correlations (B G : Nat → Nat) (U W x : Nat)
    (hU : 3≤U) (ha : Admissible U B) (hW : 2≤W)
    (hcols : ∀ i, i<W → nextColumns B U i=G i)
    (hold : PreviousDomain B U) (hx : 1≤x) (hx3 : x≤3)
    (hi : IncomingPositive x G W) : PreviousPositive x B G U := by
  have bm := carry_bounded B U ha.2.2.1 (U-2) (by omega)
  have low : carry B 2=(B 1+carry B 1)/10 := rfl
  have high := (folded_carry_transition B U 1 (by omega) ha.2.2.2.1).2
  have idx : U-1-1=U-2 := by omega
  rw [idx] at high
  have col := hcols 1 (by omega)
  rcases hold with hn | hg
  · have l1 : carry B 1=0 := by
      change (B 0+0)/10=0
      rw [hn.2.1]
    have l2 : carry B 2=0 := by
      rw [l1, Nat.add_zero] at low
      rcases hn.2.2.2 with hb | hb | hb | hb <;>
        simpa only [hb, Nat.reduceDiv] using low
    have cell := next_column_no_overflow B U 1 (by omega) ha.2.2.2.1 hn.1
    simp only [Nat.reduceAdd, idx, col, l1, l2, hn.2.2.1,
      Nat.add_zero, Nat.mul_zero] at cell
    apply Or.inl
    refine ⟨hn.1, hn.2.1, l1, l2, hn.2.2.1, ?_⟩
    apply scalar_previous_nongrowing (B 1) (carry B (U-2)) (G 1) x
      hn.2.2.2 bm hx hx3 cell
    rcases hi.2 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · have l1 : carry B 1=0 := by
      change (B 0+0)/10=0
      rw [hg.2.1]
    have cell := next_column_overflow_interior B U 1 (by omega)
      (by omega) ha.2.2.2.1 hg.1
    have topidx : U-1+1=U := by omega
    simp only [Nat.reduceAdd, Nat.reduceSub, topidx, col, hg.1,
      hg.2.1, hg.2.2.1, l1, Nat.add_zero, Nat.add_assoc] at cell
    rw [l1, Nat.add_zero] at low
    rw [hg.2.2.1] at high
    apply Or.inr
    refine ⟨hg.1, hg.2.1, l1, hg.2.2.1, ?_⟩
    apply scalar_previous_growing (B 1) (carry B (U-2)) (G 1)
      (carry B 2) x hg.2.2.2 bm hx3 low high cell
    rcases hi.2 with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1

/-- The growing predecessor's source-nine alternative cannot choose an
independent third cell once the SAME G third coefficient is at least9. -/
theorem growing_nine_previous_third (B G : Nat → Nat) (U : Nat)
    (hU : 3≤U) (ha : Admissible U B) (hg : carry B U=1)
    (h1 : B 1=9) (hl2 : carry B 2=0)
    (hr1 : carry B (U-1)=1) (hr2 : carry B (U-2)=1)
    (hcol : nextColumns B U 2=G 2) (hG : 9≤G 2) :
    B 2=9 ∧ G 2=9 ∧ carry B 3=0 ∧ carry B (U-3)=1 := by
  have b := ha.2.2.1 2 (by omega)
  have lo := carry_bounded B U ha.2.2.1 3 (by omega)
  have hi := carry_bounded B U ha.2.2.1 (U-3) (by omega)
  have low : carry B 3=(B 2+carry B 2)/10 := rfl
  rw [hl2, Nat.add_zero] at low
  have high := (folded_carry_transition B U 2 (by omega) ha.2.2.2.1).2
  have idx : U-1-2=U-3 := by omega
  rw [idx, hr2] at high
  have cell := next_column_overflow_interior B U 2 (by omega)
    (by omega) ha.2.2.2.1 hg
  have topidx : U-2+1=U-1 := by omega
  simp only [Nat.reduceAdd, Nat.reduceSub, topidx, hcol, h1, hl2, hr1, hr2] at cell
  omega

/-- The still-live nongrowing source-four family keeps its own source-nine
wrap, instead of inheriting the excluded growing predecessor pattern. -/
def NongrowingThirdCases (B G : Nat → Nat) (U : Nat) : Prop :=
  (B 2=9 ∧ carry B (U-3)=1 ∧ carry B 3=0 ∧ G 2=9) ∨
  (B 2=14 ∧ carry B (U-3)=1 ∧ carry B 3=1 ∧ G 2=9) ∨
  (B 2=15 ∧ carry B 3=1 ∧ G 2=10+carry B (U-3)) ∨
  (B 2=16 ∧ carry B (U-3)=0 ∧ carry B 3=1 ∧ G 2=12)

theorem nongrowing_previous_third (B G : Nat → Nat) (U : Nat)
    (hU : 3≤U) (ha : Admissible U B) (hng : carry B U=0)
    (hl2 : carry B 2=0) (hr2 : carry B (U-2)=1)
    (hcol : nextColumns B U 2=G 2) (hGlo : 9≤G 2) (hGhi : G 2≤12) :
    NongrowingThirdCases B G U := by
  have b := ha.2.2.1 2 (by omega)
  have hi := carry_bounded B U ha.2.2.1 (U-3) (by omega)
  have lo := carry_bounded B U ha.2.2.1 3 (by omega)
  have low : carry B 3=(B 2+carry B 2)/10 := rfl
  rw [hl2, Nat.add_zero] at low
  have high := (folded_carry_transition B U 2 (by omega) ha.2.2.2.1).2
  have idx : U-1-2=U-3 := by omega
  rw [idx, hr2] at high
  have cell := next_column_no_overflow B U 2 (by omega) ha.2.2.2.1 hng
  simp only [Nat.reduceAdd, idx, hcol, hl2, hr2, Nat.add_zero] at cell
  unfold NongrowingThirdCases
  rcases bit_cases (carry B (U-3)) hi with hb | hb
  · rw [hb] at high cell
    omega
  · rw [hb] at high cell
    omega

#print axioms positive_second_downstream
#print axioms positive_one_next_small
#print axioms positive_second_incoming
#print axioms positive_one_incoming_third
#print axioms positive_previous_correlations
#print axioms growing_nine_previous_third
#print axioms nongrowing_previous_third

end Direct196Nongrowth.KFourPositiveSecondCore
