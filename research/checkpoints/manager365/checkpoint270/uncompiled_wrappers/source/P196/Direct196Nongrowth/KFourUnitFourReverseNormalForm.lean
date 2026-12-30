import P196.Direct196Nongrowth.KFourUnitFourSmallCouplings
import P196.Direct196Nongrowth.KFourUnitFourReverseDepartureCore

/-! Refine the existing reverse first departure on the SAME actual
x/b/g/e/y/z tuple and the SAME j/k. The E0 successor is already forced
by the frozen small-coupling supplier. Its old conditional first m is
consumed once, then all original result fields are retained literally.
SOURCE_ONLY_UNCOMPILED; actual object/runtime context remains unbound. -/
namespace Direct196Nongrowth.KFourUnitFourReverseNormalForm

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourPositiveInterior
open Direct196Nongrowth.KFourUnitFourExitSix
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExits
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore

open Direct196Nongrowth.KFourUnitFourSmallCouplings
open Direct196Nongrowth.KFourUnitFourReverseDepartureCore

set_option autoImplicit false
set_option Elab.async false

def ReverseNormalizedIncomingInteriorRestriction (A B G E Y Z : Nat → Nat) (V U : Nat) : Prop :=
  InitialIncomingPorts Y Z V ∧
  (∀ i, i < V →
    A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
      20 * (carry Z (i + 1) + backCarry Z V i) =
      4 * Z i + carry Y i + backCarry Y V (i + 1) +
        2 * carry Z i + 2 * backCarry Z V (i + 1)) ∧
  ∃ j k, 3 ≤ j ∧ j < U ∧ 2 * j + 2 ≤ U ∧
    (∀ i, 2 ≤ i → i < j → B i = 9) ∧
    (∀ i, 2 ≤ i → i < j → E i = 0) ∧
    NineCut B G U j ∧ NineExit B G E U j ∧
    j + 1 ≤ k ∧ k < U + 1 ∧ 2 * k < U + 1 ∧ 10 ≤ E k ∧
    (∀ i, 3 ≤ i → i < j → A i = 9 ∧ IncomingNineCut A V i) ∧
    IncomingNineCut A V j ∧
    4 ≤ A j ∧ A j ≤ 8 ∧ carry A (j + 1) = 0 ∧ B j = A j + 10 ∧
    E j + 9 = 2 * A j + backCarry B U (j + 1) ∧
    E j = 2 * A j + backCarry B U (j + 1) - 9 ∧
    TripleLowCut E (U + 1) j ∧
    (∀ i, 2 ≤ i → i < j → row1 E (U + 1) i ≤ 1 ∧ row2 E (U + 1) i ≤ 3) ∧
    Direct196Nongrowth.TripleLowGuard
      (2 * A j + backCarry B U (j + 1) - 9)
      (carry E (U - j)) (carry (row1 E (U + 1)) (U - j))
      (carry (row2 E (U + 1)) (U - j)) ∧
    E j ≠ 6 ∧ ¬ (A j = 7 ∧ backCarry B U (j + 1) = 1) ∧
    (E j = 4 → FourLowerNext A B G E V U j) ∧
    (E j = 0 → ZeroNext A B G E V U j ∧
      (E (j + 1) = 0 →
        ∃ m, j + 1 + 1 ≤ m ∧ m < k ∧ ReverseNineCut A B G V U m ∧
          ReverseDeparture A B G E V U m ∧
          (∀ i, j + 1 + 1 ≤ i → i < m →
            A i = 9 ∧ B i = 9 ∧ G i = 9 ∧ E i = 0 ∧
              ReverseNineCut A B G V U i))) ∧
    (E j = 1 → OneFollowing A B G E V U j) ∧
    (E j = 2 → TwoFollowing A B G E V U j) ∧
    (E j = 3 → ThreeFollowing A B G E V U j) ∧
    (E j = 0 → E (j + 1) = 0) ∧
    (E j = 0 →
      ∃ m, j + 1 + 1 ≤ m ∧ m < k ∧
        ReverseFirstNormalForm A B G E V U m k ∧
        (∀ i, 2 ≤ i → i < m → E i = 0) ∧
        (∀ i, j + 1 + 1 ≤ i → i < m →
          A i = 9 ∧ B i = 9 ∧ G i = 9 ∧ E i = 0 ∧
            ReverseNineCut A B G V U i))

private theorem same_step_columns (n m N W : Nat) (d e : Nat → Nat)
    (hd : Canonical n d N) (he : Canonical m e W) (hs : step n = m) :
    nextWidth (columnSum d N) N = W ∧
      ∀ i, i < W → nextColumns (columnSum d N) N i = columnSum e W i := by
  obtain ⟨f, hf, hcolumns⟩ := representation_next n d (columnSum d N) N hd
    (by intro i hi; rfl)
  have hf' : Canonical m f (nextWidth (columnSum d N) N) := by
    simpa only [hs] using hf
  obtain ⟨hw, hdigits⟩ := SevenColumnKernel.PalindromeBridge.canonical_unique hf' he
  refine ⟨hw, ?_⟩
  intro i hi
  have hc := hcolumns i (by omega)
  rw [hw] at hc
  have hlow := hdigits i (by omega)
  have hhigh := hdigits (W - 1 - i) (by omega)
  simpa only [columnSum, reflected, hlow, hhigh] using hc.symm

private theorem refine_retained_reverse
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5)
    (hp : RetainedIncomingPorts U V R M b x z y)
    (hE1 : columnSum e L 1 = 1)
    (hI : SmallCoupledIncomingInteriorRestriction (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) :
    ReverseNormalizedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U := by
  have hBng : carry (columnSum b U) U = 0 := by
    rcases hmodes with h | h
    · exact h.1
    · have h9 := h.2.1; omega
  have hUW : U = W := by
    simpa only [nextWidth, hBng, if_true] using hwidth
  subst W
  have hUL := hF.incoming_width
  subst L
  let A := columnSum x V
  let B := columnSum b U
  let G := columnSum g U
  let E := columnSum e (U + 1)
  have hUV : U = V + 1 := hp.1.1.1
  have hAg : carry A V = 1 := hp.1.1.2.2.1
  have haA : Admissible V A := NormalizationBridge.canonical_admissible _ _ _ hx
  have haB : Admissible U B := NormalizationBridge.canonical_admissible _ _ _ hb
  have haG : Admissible U G :=
    NormalizationBridge.canonical_admissible _ _ _ hF.incoming
  have haE : Admissible (U + 1) E :=
    NormalizationBridge.canonical_admissible _ _ _ hF.full.profiled.run.start
  have hEdges : SameEdges B G E U :=
    ⟨haB, haG, hBng, hF.incoming_carry, hcolumns, hF.incoming_columns⟩
  have hmapA := (same_step_columns (orbit 196 (t - 6)) (orbit 196 (t - 5))
    V U x b hx hb hXB).2
  have hcar := hF.full.profiled.run.literal_carries t (U + 1) 4 d e
  have hz0 : carry E (U + 1) = 0 := hcar.1
  have hz1 : carry (row1 E (U + 1)) (U + 1) = 0 := hcar.2.1 (by omega)
  have hz2 : carry (row2 E (U + 1)) (U + 1) = 0 := hcar.2.2.1 (by omega)
  have hfinal : ∀ i, i < U + 1 → row3 E (U + 1) i ≤ 9 := by
    intro i hi
    have h := hF.full.profiled.final_low i hi
    have z1 : carry (nextColumns E (U + 1)) (U + 1) = 0 := hz1
    simpa only [row3, row2, row1, OverflowCarryNormalization.iterPairs, nextWidth,
      hz0, z1, if_true, Nat.reduceSub] using h
  have hLow : LowWordContext E (U + 1) := ⟨haE, hz0, hz1, hz2, hfinal⟩
  have hC : CoupledRows A B G E V U := ⟨haA, hAg, hUV, hmapA, hEdges, hLow⟩
  obtain ⟨hInit, hBalance, j, k, hj, hju, hleft, hBband, hEband,
    hcut, hexit, hjk, hk, hhalf, hlarge, hAband, hAcut, hA4, hA8,
    hAlow, hBvalue, hEbalance, hEvalue, hzero, hsmall, hguard, hne, hno,
    hFour, hZero, hOne, hTwo, hThree, hZeroForced⟩ := hI
  have hd := positive_second_downstream E (U + 1) (by omega) haE hz0 hz1 hz2
    hF.post_outer (by omega) hF.post_second hfinal
  have hlH2 : carry (row2 E (U + 1)) 2 = 0 := by
    have h := hd.second_cases
    simp only [SecondPortCases, hE1] at h
    omega
  have hstart : TripleLowCut E (U + 1) 2 :=
    ⟨hd.source_low2, hd.first_low2, hlH2⟩
  have hReverse : E j = 0 →
      ∃ m, j + 1 + 1 ≤ m ∧ m < k ∧
        ReverseFirstNormalForm A B G E V U m k ∧
        (∀ i, 2 ≤ i → i < m → E i = 0) ∧
        (∀ i, j + 1 + 1 ≤ i → i < m →
          A i = 9 ∧ B i = 9 ∧ G i = 9 ∧ E i = 0 ∧
            ReverseNineCut A B G V U i) := by
    intro hEzero
    have hnext := hZeroForced hEzero
    obtain ⟨m, hm0, hmk, hms, hmd, hmband⟩ := (hZero hEzero).2 hnext
    have hwhole : ∀ i, 2 ≤ i → i < m → E i = 0 := by
      intro i hi him
      by_cases hlt : i < j
      · exact hEband i hi hlt
      · by_cases heq : i = j
        · simpa only [heq] using hEzero
        · by_cases heq1 : i = j + 1
          · simpa only [heq1] using hnext
          · exact (hmband i (by omega) him).2.2.2.1
    have hN := first_reverse_normal_form A B G E V U m k hC hms hmd
      hstart (by omega) hmk hhalf hlarge hwhole
    exact ⟨m, hm0, hmk, hN, hwhole, hmband⟩
  exact ⟨hInit, hBalance, j, k, hj, hju, hleft, hBband, hEband,
    hcut, hexit, hjk, hk, hhalf, hlarge, hAband, hAcut, hA4, hA8,
    hAlow, hBvalue, hEbalance, hEvalue, hzero, hsmall, hguard, hne, hno,
    hFour, hZero, hOne, hTwo, hThree, hZeroForced, hReverse⟩

theorem same_supplied_positive_reverse_normal_form
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    columnSum e L 1 = 1 →
      ReverseNormalizedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U := by
  intro hE1
  have hI := KFourUnitFourSmallCouplings.same_supplied_positive_small_couplings
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp hE1
  exact refine_retained_reverse t L W U V R M d e g b x z y
    hF hb hwidth hcolumns hmodes hx hXB h0 hp hE1 hI

theorem complete_four_first_hit_unit_four_reverse_normal_form (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          (((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            ReverseNormalizedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U)) := by
  obtain ⟨hOld, b, U, hb, hwidth, hcolumns, hmodes, h225, houter, hNoEarly,
    hIncoming, hThird⟩ :=
    KFourUnitFourSmallCouplings.complete_four_first_hit_unit_four_small_couplings
      t L W d e g ht hcan hfirst hpal hfull hg hov
  refine ⟨hOld, b, U, hb, hwidth, hcolumns, hmodes, h225, houter, hNoEarly,
    hIncoming, ?_⟩
  rintro ⟨h0, h1, h2, hUnit⟩
  obtain ⟨x, V, z, y, R, M, hx, hz, hy, hZY, hYX, hXB, hp, hI⟩ :=
    hThird ⟨h0, h1, h2, hUnit⟩
  refine ⟨x, V, z, y, R, M, hx, hz, hy, hZY, hYX, hXB, hp, ?_⟩
  intro hE1
  exact refine_retained_reverse t L W U V R M d e g b x z y hOld
    hb hwidth hcolumns hmodes hx hXB h0 hp hE1 (hI hE1)

#print axioms same_supplied_positive_reverse_normal_form
#print axioms complete_four_first_hit_unit_four_reverse_normal_form

end Direct196Nongrowth.KFourUnitFourReverseNormalForm
