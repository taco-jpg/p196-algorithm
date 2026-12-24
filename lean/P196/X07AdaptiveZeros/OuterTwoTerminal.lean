import P196.X07AdaptiveZeros.OuterTwoWidth

/-! Terminal information discarded by the free prefix potential. The
finite inverse is applied only after identification with the actual
prefix transition. Positivity of the preceding full row is a separate
physical obligation, not inferred from its two retained columns. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets
open OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

private theorem outer_two_terminal_finite :
    ∀ a ∈ List.range 19, ∀ b ∈ List.range 19, ∀ e ∈ [0,1], 0<a →
      outerTwoNext a b e=(1,0) →
        a=10 ∧ b=9 ∧ e=0 ∧ outerTwoCarry a b e=1 := by decide

theorem outer_two_terminal_inverse (a b e : Nat)
    (ha : 0<a) (ha18 : a≤18) (hb : b≤18) (he : e≤1)
    (ht : outerTwoNext a b e=(1,0)) :
    a=10 ∧ b=9 ∧ e=0 ∧ outerTwoCarry a b e=1 := by
  exact outer_two_terminal_finite a (by simp; omega) b (by simp; omega)
    e (by simp; omega) ha ht

theorem actual_two_terminal_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2≤L)
    (h0 : nextColumns q L 0=1) (h1 : nextColumns q L 1=0) :
    q 0=10 ∧ q 1=9 ∧ carry q (L-2)=0 ∧ carry q L=1 := by
  obtain ⟨ht,hg⟩ := outer_two_actual_transition q L ha hL
  rw [h0,h1] at ht
  have hi := outer_two_terminal_inverse (q 0) (q 1) (carry q (L-2))
    ha.2.1 (ha.2.2.1 0 (by omega)) (ha.2.2.1 1 (by omega))
    (carry_bounded q L ha.2.2.1 (L-2) (by omega)) ht
  rw [hg] at hi
  exact hi

theorem outer_two_predecessor_potential : outerTwoPotential 10 9=15 := by decide

/-- The exact actual prefix of the immediately preceding model state.
No claim about the remaining predecessor columns is used here. -/
theorem regular_model_return_predecessor_prefix (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+1))=val 10 (W 10 s)) :
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0=10 ∧
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 1=9 ∧
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+3 := by
  obtain ⟨hw,h0⟩ := regular_model_return_data r (h+1) s hr he
  have h1 := regular_model_return_second r (h+1) s hr he
  let q := regularColumns r
  let L := (phaseWord 16 r).length
  have hlen : L=2*r+10 := phase16_length r (by omega)
  have ha := iterPairs_admissible q L h (regular_admissible r)
  have hmono := PaperBandBudgets.iter_width q L h (regular_admissible r)
  have hL : 2≤(iterPairs q L h).1 := by omega
  have h0' : nextColumns (iterPairs q L h).2 (iterPairs q L h).1 0=1 := h0
  have h1' : nextColumns (iterPairs q L h).2 (iterPairs q L h).1 1=0 := h1
  obtain ⟨hp0,hp1,_,hg⟩ := actual_two_terminal_inverse (iterPairs q L h).2
    (iterPairs q L h).1 ha hL h0' h1'
  have hwidth := PaperLowCenters.width_add_carry
    (iterPairs q L h).2 (iterPairs q L h).1 ha
  change (iterPairs q L (h+1)).1=(iterPairs q L h).1+
    carry (iterPairs q L h).2 (iterPairs q L h).1 at hwidth
  change (iterPairs q L (h+1)).1=2*s+4 at hw
  refine ⟨hp0,hp1,?_⟩
  change (iterPairs q L h).1=2*s+3
  rw [hg] at hwidth
  omega

/-- Conditional terminal refinement: the only additional physical input
is exhaustion of the tracked gap one step before the actual return. -/
theorem regular_return_of_predecessor_gap_empty (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+1))=val 10 (W 10 s))
    (hempty : ¬(regularGap r h).1<(regularGap r h).2) :
    6*r+13≤5*s := by
  obtain ⟨h0,h1,hw⟩ := regular_model_return_predecessor_prefix r h s hr he
  have hlen := phase16_length r (by omega)
  have hinit := regular_initial_two_width_charge r hr
  have hgapLength : gapLength (regularGap r h)=0 := by
    unfold gapLength
    omega
  have hterminal : twoGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h=30 := by
    change liveBoundaryPotential
        (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        (regularGap r h)+
      2*outerTwoPotential ((iterPairs (regularColumns r)
        (phaseWord 16 r).length h).2 0)
        ((iterPairs (regularColumns r) (phaseWord 16 r).length h).2 1)=30
    rw [liveBoundaryPotential,if_neg hempty,h0,h1,outer_two_predecessor_potential]
  have hp := two_gap_width_charge_trajectory (regularColumns r)
    (phaseWord 16 r).length 8 r h (regular_admissible r) (by omega) (by omega) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  change 4*(r-8)+twoGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r h+10*(phaseWord 16 r).length≤
    4*gapLength (regularGap r h)+twoGapWidthPotential (regularColumns r)
      (phaseWord 16 r).length 8 r 0+
        10*(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hp
  rw [hgapLength,hterminal,hinit,hw] at hp
  omega

#print axioms outer_two_terminal_inverse
#print axioms actual_two_terminal_inverse
#print axioms outer_two_predecessor_potential
#print axioms regular_model_return_predecessor_prefix
#print axioms regular_return_of_predecessor_gap_empty
end X07AdaptiveZeros
