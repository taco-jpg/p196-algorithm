import Lean
import P196.Actual196FourteenSourceEighteenOneGrowing
import P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing

/-! New epsilon0 restriction for the original actual older growing row.
The entire original port profile is retained. The two excluded prefixes use
the SAME canonical flat predecessor and the accepted seven-sixteen bound. -/
namespace P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonZeroActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenOneGrowing
open Actual196FourteenSourceNineReturnSlice (nongrowing_uncons nongrowing_prefix prefix_three prefix_four)
open Earlier000OlderSixNineZeroThetaGrowing

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

open Lean in
macro "acceptedFifteenRelationZero" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Actual196FourteenSourceEighteenOneGrowing
    `Actual196FourteenSourceEighteenOneGrowing.actual_fifteen_nongrowing_relation))

private theorem nongrowing_fifteen_twelve_zero_false
    (x : Nat) (s : List Nat) (h : NoOverflow [15,12,0,x] s 0 0) : False := by
  obtain ⟨A,p,s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hfirst : A = 7 ∧ p = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  obtain ⟨rfl,rfl⟩ := hfirst
  obtain ⟨B,q,s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hsecond : B = 16 ∧ q = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  obtain ⟨rfl,rfl⟩ := hsecond
  obtain ⟨C,r,s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
  omega

private theorem nongrowing_fifteen_twelve_nine_ten_eighteen
    (s : List Nat) (h : NoOverflow [15,12,9,10,18] s 0 0) :
    s = [7,16,4,5,9] := by
  obtain ⟨A,p,s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  have hfirst : A = 7 ∧ p = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  obtain ⟨rfl,rfl⟩ := hfirst
  obtain ⟨B,q,s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hsecond : B = 16 ∧ q = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  obtain ⟨rfl,rfl⟩ := hsecond
  obtain ⟨C,r,s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hthird : (C = 4 ∨ C = 9) ∧ r = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  obtain ⟨hCcases,rfl⟩ := hthird
  obtain ⟨D,z,s4,hs3,hD,hz,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨E,n,s5,hs4,hE,hn,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  cases tail4
  rcases hCcases with rfl | rfl
  · have hfourth : D = 5 ∧ z = 0 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
    obtain ⟨rfl,rfl⟩ := hfourth
    have hfifth : E = 9 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
      omega
    subst E
    rw [hs0,hs1,hs2,hs3,hs4]
  · have hfourth : D = 4 ∧ z = 1 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3
      omega
    obtain ⟨rfl,rfl⟩ := hfourth
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy4 hv4
    omega

theorem actual_fifteen_twelve_zero_impossible
    (t L x : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [15,12,0,x]) : False := by
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    acceptedFifteenRelationZero t L 12 0 x d hL hd hp
  exact nongrowing_fifteen_twelve_zero_false x _ hno

theorem actual_fifteen_twelve_nine_ten_eighteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [15,12,9,10,18]) : False := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  change columnSum d L 0 = 15 at h0
  change columnSum d L 1 = 12 at h1
  change columnSum d L 2 = 9 at h2
  change columnSum d L 3 = 10 at h3
  change columnSum d L 4 = 18 at h4
  have hp4 : wordPrefix (columnSum d L) 4 = [15,12,9,10] := by
    rw [prefix_four,h0,h1,h2,h3]
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    acceptedFifteenRelationZero t L 12 9 10 d hL hd hp4
  have hq : Admissible K (columnSum e K) := canonical_admissible _ _ _ he
  have himage : wordPrefix (nextColumns (columnSum e K) K) 5 =
      [15,12,9,10,18] := by
    change [nextColumns (columnSum e K) K 0,
      nextColumns (columnSum e K) K 1,nextColumns (columnSum e K) K 2,
      nextColumns (columnSum e K) K 3,nextColumns (columnSum e K) K 4] = _
    rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega),h0,h1,h2,h3,h4]
  have hno5 := nongrowing_prefix (columnSum e K) K 5
    [15,12,9,10,18] hq (by omega) ho himage
  have hsource := nongrowing_fifteen_twelve_nine_ten_eighteen _ hno5
  have e0 := congrArg (fun xs : List Nat => xs.getD 0 0) hsource
  have e1 := congrArg (fun xs : List Nat => xs.getD 1 0) hsource
  have e2 := congrArg (fun xs : List Nat => xs.getD 2 0) hsource
  have e3 := congrArg (fun xs : List Nat => xs.getD 3 0) hsource
  change columnSum e K 0 = 7 at e0
  change columnSum e K 1 = 16 at e1
  change columnSum e K 2 = 4 at e2
  change columnSum e K 3 = 5 at e3
  have heprefix : wordPrefix (columnSum e K) 4 = [7,16,4,5] := by
    rw [prefix_four,e0,e1,e2,e3]
  have hbound := (actual_seven_high_third_bounds
    (t-1) K 16 4 5 e (by omega) he heprefix (Or.inr rfl)).2 rfl
  omega

theorem actual_zero_theta_epsilon_zero_leading_zero_bits
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hports : SixNineZeroThetaGrowingPorts (columnSum d L) L 0) :
    SixNineZeroThetaGrowingPorts (columnSum d L) L 0 ∧
    DecimalDigits.carry (columnSum d L) (L-1) = 0 ∧
    DecimalDigits.carry (columnSum d L) (L-2) = 0 ∧
    DecimalDigits.carry (columnSum d L) 2 = 0 ∧
    DecimalDigits.carry (columnSum d L) 3 = 0 ∧
    wordPrefix (columnSum d L) 3 = [15,3,0] := by
  let q := columnSum d L
  have hq : Admissible L q := canonical_admissible _ _ _ hd
  have hkeep := hports
  obtain ⟨h0,hl1,h1,hl2,hcases⟩ := hports
  change q 0 = 15 at h0
  change q 1 = 3+9*DecimalDigits.carry q (L-1) at h1
  change DecimalDigits.carry q 2 = DecimalDigits.carry q (L-1) at hl2
  have heps : q 2 = 9*DecimalDigits.carry q (L-2) ∧
      DecimalDigits.carry q 3 = DecimalDigits.carry q (L-2) ∧
      DecimalDigits.carry q (L-2) ≤ DecimalDigits.carry q (L-1) ∧
      q 3 = 1+9*DecimalDigits.carry q (L-3) ∧
      DecimalDigits.carry q 4 = DecimalDigits.carry q (L-3) ∧
      q 4 = 9+9*DecimalDigits.carry q (L-4) ∧
      DecimalDigits.carry q 5 = DecimalDigits.carry q (L-4) ∧
      DecimalDigits.carry q (L-3) ≤ DecimalDigits.carry q (L-4) ∧
      (DecimalDigits.carry q (L-4) = 0 →
       DecimalDigits.carry q (L-5) = 0) := by
    rcases hcases with hzero | hone
    · exact hzero.2
    · omega
  obtain ⟨h2,hl3,hba,h3,hl4,h4,hl5,hcd,hend⟩ := heps
  have haBound := carry_bounded q L hq.2.2.1 (L-1) (Nat.sub_le L 1)
  have hbBound := carry_bounded q L hq.2.2.1 (L-2) (Nat.sub_le L 2)
  have hcBound := carry_bounded q L hq.2.2.1 (L-3) (Nat.sub_le L 3)
  have hdBound := carry_bounded q L hq.2.2.1 (L-4) (Nat.sub_le L 4)
  have ha0 : DecimalDigits.carry q (L-1) = 0 := by
    by_cases ha0 : DecimalDigits.carry q (L-1) = 0
    · exact ha0
    · have ha1 : DecimalDigits.carry q (L-1) = 1 := by omega
      have hq1 : q 1 = 12 := by omega
      have hb1 : DecimalDigits.carry q (L-2) = 1 := by
        by_cases hb0 : DecimalDigits.carry q (L-2) = 0
        · have hq2 : q 2 = 0 := by omega
          have hp4 : wordPrefix q 4 = [15,12,0,q 3] := by
            rw [prefix_four,h0,hq1,hq2]
          exact False.elim (actual_fifteen_twelve_zero_impossible
            t L (q 3) d hL hd hp4)
        · omega
      have hq2 : q 2 = 9 := by omega
      have hrev : (q 2+DecimalDigits.carry q (L-3))/10 =
          DecimalDigits.carry q (L-2) := by
        simpa only [Nat.sub_sub,Nat.reduceAdd] using
          (folded_carry_transition q L 2 (by omega) hq.2.2.2.1).2.symm
      have hc1 : DecimalDigits.carry q (L-3) = 1 := by omega
      have hd1 : DecimalDigits.carry q (L-4) = 1 := by omega
      have hq3 : q 3 = 10 := by omega
      have hq4 : q 4 = 18 := by omega
      have hp5 : wordPrefix q 5 = [15,12,9,10,18] := by
        change [q 0,q 1,q 2,q 3,q 4] = _
        rw [h0,hq1,hq2,hq3,hq4]
      exact False.elim (actual_fifteen_twelve_nine_ten_eighteen_impossible
        t L d hL hd hp5)
  have hb0 : DecimalDigits.carry q (L-2) = 0 := by omega
  have hlow2 : DecimalDigits.carry q 2 = 0 := by omega
  have hlow3 : DecimalDigits.carry q 3 = 0 := by omega
  have hp3 : wordPrefix q 3 = [15,3,0] := by
    rw [prefix_three,h0,h1,h2,ha0,hb0]
  exact ⟨hkeep,ha0,hb0,hlow2,hlow3,hp3⟩

#print axioms actual_fifteen_twelve_zero_impossible
#print axioms actual_fifteen_twelve_nine_ten_eighteen_impossible
#print axioms actual_zero_theta_epsilon_zero_leading_zero_bits
end P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonZeroActual
