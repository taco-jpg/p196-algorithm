import P196.NeutralNineCap.AlternatingOverflowFifthRank

/-! An actual flat/growing pair supplies the fifth-rank interfaces.
Both deeper ports are original carries of the SAME source and its
actual flat successor. The compatibility statement uses the given
actual next joint pair, with no additional growing-head filter. -/
namespace NeutralNineCap.AlternatingOverflowFifthPhysicalBridge
open DecimalDigits FoldedDecimal
open NeutralNineCap.AlternatingOverflowJointStep
open NeutralNineCap.AlternatingOverflowFifthCoefficient
open NeutralNineCap.AlternatingOverflowFifthRank
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem phaseA_ge_ten (p : Nat) : 10 ≤ phaseA p := by
  by_cases h0 : p = 0
  · simp only [phaseA, if_pos h0] <;> omega
  · by_cases h1 : p = 1
    · simp only [phaseA, if_neg h0, if_pos h1] <;> omega
    · by_cases h2 : p = 2
      · simp only [phaseA, if_neg h0, if_neg h1, if_pos h2] <;> omega
      · simp only [phaseA, if_neg h0, if_neg h1, if_neg h2] <;> omega

/-- A genuine pair transition with the specified next joint phase
satisfies the literal fifth-rank compatibility predicate and both
coefficient updates. The finite rank theorem itself is not used. -/
theorem actual_pair_fifth_compatible
    (W : Nat) (q : Nat → Nat) (hAd : Admissible W q)
    (hW : 5 ≤ W) (hhead : q 0 = 8) (p : Fin 4)
    (hphaseA : q 1 = phaseA p.val)
    (hphaseX : q 2 = phaseX p.val)
    (hback : carry q (W-1) = 1) (hflat : carry q W = 0)
    (hgrow : carry (nextColumns q W) W = 1)
    (hnext :
      (nextColumns (nextColumns q W) W 1,
        nextColumns (nextColumns q W) W 2) =
      (phaseA (nextPhase p.val), phaseX (nextPhase p.val))) :
    let Q := nextColumns q W
    let u := carry q (W-5)
    let v := carry Q (W-5)
    u ≤ 1 ∧ v ≤ 1 ∧
      jointCompatible p.val (q 3) (q 4) u v = true ∧
      nextColumns Q W 3 = nextFourth p.val (q 3) (q 4) u v ∧
      nextColumns Q W 4 = nextFifth p.val (q 3) (q 4) u v := by
  let Q : Nat → Nat := nextColumns q W
  let u := carry q (W-5)
  let v := carry Q (W-5)
  have hsecond : 10 ≤ q 1 := by
    rw [hphaseA]
    exact phaseA_ge_ten p.val
  have hw : nextWidth q W = W := by
    simp only [nextWidth, hflat, ite_true]
  have hQ : Admissible W Q := by
    simpa only [hw] using NormalizationBridge.admissible_next q W hAd
  have huBound : u ≤ 1 := by
    exact carry_bounded q W hAd.2.2.1 (W-5) (by omega)
  have hvBound : v ≤ 1 := by
    exact carry_bounded Q W hQ.2.2.1 (W-5) (by omega)

  have hfifth := actual_pair_fifth_lift W q hAd hW
    hhead hsecond hback hflat hgrow
  change
    carry q (W-4) = (q 4+u)/10 ∧
    carry Q (W-4) = (Q 4+v)/10 ∧
    Q 4 = flatFifth (q 2) (q 3) (q 4) u ∧
    nextColumns Q W 3 =
      NeutralNineCap.AlternatingOverflowFourthCoefficient.fourthStep
        (q 1) (q 2) (q 3) ((q 4+u)/10) ((Q 4+v)/10) ∧
    nextColumns Q W 4 =
      fifthStep (q 1) (q 2) (q 3) (q 4) u v at hfifth
  rcases hfifth with ⟨hu4, hv4, hQ4, hR3, hR4⟩

  have hc1 : carry q 1 = 0 := by
    change (q 0+0)/10 = 0
    rw [hhead]
  have hq1 := hAd.2.2.1 1 (by omega)
  have hc2 : carry q 2 = 1 := by
    change (q 1+carry q 1)/10 = 1
    rw [hc1]
    omega
  have hc3 : carry q 3 = (q 2+1)/10 := by
    change (q 2+carry q 2)/10 = (q 2+1)/10
    rw [hc2]
  have hc4 : carry q 4 = (q 3+(q 2+1)/10)/10 := by
    change (q 3+carry q 3)/10 = (q 3+(q 2+1)/10)/10
    rw [hc3]
  have hs3 : W-1-3 = W-4 := by omega
  have hu3 : carry q (W-3) =
      (q 3+inducedU4 (q 4) u)/10 := by
    simpa only [hs3, hu4, inducedU4] using
      (folded_carry_transition q W 3 (by omega) hAd.2.2.2.1).2

  have hQ3eq : Q 3+
      10*((q 3+(q 2+1)/10)/10+(q 3+inducedU4 (q 4) u)/10) =
      2*q 3+(q 2+1)/10+inducedU4 (q 4) u := by
    have he := next_column_no_overflow q W 3
      (by omega) hAd.2.2.2.1 hflat
    simpa only [Nat.reduceAdd, hc3, hc4, hs3, hu3, hu4, inducedU4] using he
  have hQ3 : Q 3 = flatFourth p.val (q 3) (q 4) u := by
    rw [hphaseX] at hQ3eq
    change Q 3 = 2*q 3+(phaseX p.val+1)/10+inducedU4 (q 4) u-
      10*((q 3+(phaseX p.val+1)/10)/10+(q 3+inducedU4 (q 4) u)/10)
    omega

  have hv4Rank : carry Q (W-4) =
      inducedV4 p.val (q 3) (q 4) u v := by
    simpa only [inducedV4, hQ4, hphaseX] using hv4
  have hv3 : carry Q (W-3) =
      (flatFourth p.val (q 3) (q 4) u+
        inducedV4 p.val (q 3) (q 4) u v)/10 := by
    simpa only [hs3, hQ3, hv4Rank] using
      (folded_carry_transition Q W 3 (by omega) hQ.2.2.2.1).2

  have hjoint := actual_pair_joint_step W q hAd
    hhead hsecond hback hflat hgrow
  change (nextColumns Q W 1, nextColumns Q W 2) =
    jointStep (q 1) (q 2) (carry q (W-3)) (carry Q (W-3)) at hjoint
  rw [hphaseA, hphaseX, hu3, hv3] at hjoint
  have hcompatEq :
      jointStep (phaseA p.val) (phaseX p.val)
        ((q 3+inducedU4 (q 4) u)/10)
        ((flatFourth p.val (q 3) (q 4) u+
          inducedV4 p.val (q 3) (q 4) u v)/10) =
      (phaseA (nextPhase p.val), phaseX (nextPhase p.val)) :=
    hjoint.symm.trans hnext
  have hcompatible : jointCompatible p.val (q 3) (q 4) u v = true := by
    simpa only [jointCompatible, beq_iff_eq] using hcompatEq

  have hnextFourth :
      nextColumns Q W 3 = nextFourth p.val (q 3) (q 4) u v := by
    simpa only [nextFourth, inducedU4, inducedV4, hQ4, hphaseA, hphaseX] using hR3
  have hnextFifth :
      nextColumns Q W 4 = nextFifth p.val (q 3) (q 4) u v := by
    simpa only [nextFifth, hphaseA, hphaseX] using hR4
  exact ⟨huBound, hvBound, hcompatible, hnextFourth, hnextFifth⟩

#print axioms actual_pair_fifth_compatible
end NeutralNineCap.AlternatingOverflowFifthPhysicalBridge
