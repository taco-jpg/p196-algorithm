import P196.PaperRegularNoReturn.Zeros

/-! The accepted seventeen phase words have a fixed unequal pair among their
first two reflected digits. This proves the ordinary nonpalindromic prefix
uniformly in the regular parameter, without evaluating a large numeral or a
new orbit. The r=304-only helper remains unchanged. -/
namespace X07AdaptiveZeros.CoupledRegularR304

open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private def phaseBoundaryIndex (t : Nat) : Nat :=
  if t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=10 then 1 else 0

private theorem phase_boundary_checks : ∀ t : Fin 17,
    let i := phaseBoundaryIndex t.val
    i<2 ∧
      i<(balancedRow t.val).low.length ∧
      i<(balancedRow t.val).high.length ∧
      digitAt (balancedRow t.val).low i ≠
        digitAt (balancedRow t.val).high
          ((balancedRow t.val).high.length-1-i) := by
  decide +kernel

private theorem phase_boundary_witness : ∀ t : Fin 17,
    ∃ i : Fin 2,
      i.val<(balancedRow t.val).low.length ∧
      i.val<(balancedRow t.val).high.length ∧
      digitAt (balancedRow t.val).low i.val ≠
        digitAt (balancedRow t.val).high
          ((balancedRow t.val).high.length-1-i.val) := by
  intro t
  obtain ⟨hi2,hil,hir,hne⟩ := phase_boundary_checks t
  exact ⟨⟨phaseBoundaryIndex t.val,hi2⟩,hil,hir,hne⟩

private theorem suffix_reflected_digit (A B : List Nat) (i : Nat)
    (hi : i<B.length) :
    digitAt (A++B) ((A++B).length-1-i)=
      digitAt B (B.length-1-i) := by
  rw [List.length_append]
  rw [digitAt_append_right A B (A.length+B.length-1-i) (by omega)]
  congr 1
  omega

private theorem row_low_digit (a : PaperRegularNoReturn.Row) (r i : Nat)
    (hi : i<a.low.length) :
    digitAt (a.word r) i=digitAt a.low i := by
  unfold PaperRegularNoReturn.Row.word band
  exact digitAt_append_left _ _ i hi

private theorem row_high_digit (a : PaperRegularNoReturn.Row) (r i : Nat)
    (hi : i<a.high.length) :
    digitAt (a.word r) ((a.word r).length-1-i)=
      digitAt a.high (a.high.length-1-i) := by
  let A := a.low ++ List.replicate (r-a.cut) a.x ++
    a.middle ++ List.replicate (r-a.cut) a.y
  have he : a.word r=A++a.high := by
    simp only [A,PaperRegularNoReturn.Row.word,band,List.append_assoc]
  rw [he]
  exact suffix_reflected_digit A a.high i hi

private theorem phase_digit_mismatch (r t : Nat) (hr : 20≤r) (ht : t≤16) :
    ∃ i, i<2 ∧ i<(phaseWord t r).length ∧
      digitAt (phaseWord t r) i≠
        digitAt (phaseWord t r) ((phaseWord t r).length-1-i) := by
  let a := balancedRow t
  obtain ⟨i,hil,hir,hne⟩ := phase_boundary_witness ⟨t,by omega⟩
  change i.val<a.low.length at hil
  change i.val<a.high.length at hir
  change digitAt a.low i.val≠digitAt a.high (a.high.length-1-i.val) at hne
  have hw : a.word r=phaseWord t r := balanced_phase t r ht hr
  have hiw : i.val<(a.word r).length := by
    simp only [PaperRegularNoReturn.Row.word,band,List.length_append,
      List.length_replicate]
    omega
  have hm : digitAt (a.word r) i.val≠
      digitAt (a.word r) ((a.word r).length-1-i.val) := by
    rw [row_low_digit a r i.val hil,row_high_digit a r i.val hir]
    exact hne
  exact ⟨i.val,i.isLt,by simpa only [hw] using hiw,
    by simpa only [hw] using hm⟩

private theorem phase_value_nonpal (r t : Nat) (hr : 20≤r) (ht : t≤16) :
    ¬Lychrel196.Palindrome (val 10 (phaseWord t r)) := by
  obtain ⟨i,_hi2,hi,hne⟩ := phase_digit_mismatch r t hr ht
  have hc : DecimalDigits.Canonical (val 10 (phaseWord t r))
      (digitAt (phaseWord t r)) (phaseWord t r).length :=
    (Agent422DecimalCompatibility.canonical_iff _ _ _).mp
      (phase_actual_canonical t r ht)
  intro hpal
  have hp : Lychrel196.Palindrome
      (DecimalDigits.value (digitAt (phaseWord t r)) (phaseWord t r).length) := by
    simpa only [hc.2.2.2] using hpal
  exact hne ((DecimalDigits.palindrome_value_iff
    (digitAt (phaseWord t r)) (phaseWord t r).length hc.2.1
      (Or.inr hc.2.2.1)).mp hp i hi)

/-- Every ordinary time from0 through16 is nonpalindromic for every regular
parameter r at least304. Later times use the separate padded-model argument. -/
theorem regular_initial_nonpal_uniform (r t : Nat) (hr : 304≤r) (ht : t≤16) :
    ¬Lychrel196.Palindrome
      (Lychrel196.orbit (val 10 (W 10 r)) t) := by
  have he : Lychrel196.orbit (val 10 (W 10 r)) t=val 10 (phaseWord t r) := by
    rw [PaperX07Predecessors.decimal_orbit_eq]
    exact sixteen_step_table r t (by omega) ht
  rw [he]
  exact phase_value_nonpal r t (by omega) ht

#print axioms regular_initial_nonpal_uniform

end X07AdaptiveZeros.CoupledRegularR304
