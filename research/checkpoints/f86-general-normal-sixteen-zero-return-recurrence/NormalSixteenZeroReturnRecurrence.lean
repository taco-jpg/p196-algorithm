import NormalSixteenZeroFutureReturn

namespace P196.Research.NormalSixteenZeroReturnRecurrence
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineFourTransition
open P196.Research.UpperMismatchOneSuccessor P196.Research.UniformNineEntry
open P196.Research.NormalMatchedOneSuccessor P196.Research.UniformOneBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

open P196.Research.NormalSixteenExit

open P196.Research.NormalSixteenZeroCutExclusion

open P196.Research.NormalSixteenLowerWrapSuccessor
open P196.Research.ComplementaryFutureNineStep
open P196.Research.NormalSixteenComplementaryEntry

open P196.Research.NormalSixteenEighteenFilter

open P196.Research.NormalSixteenTerminalRoom

open P196.Research.NormalSixteenNineFilter

open P196.Research.NormalSixteenNextAncestor

open P196.Research.NormalSixteenNineReturn
open P196.Research.ComplementaryFutureNineEighteenNine

open P196.Research.NormalSixteenEighteenNineExclusion

open P196.Research.NormalSixteenEighteenAncestors

open P196.Research.NormalSixteenEighteenFutureSupport

open P196.Research.NormalSixteenEighteenFiveExclusion

open P196.Research.NormalSixteenTwelveMatchedReturn

open P196.Research.NormalSixteenZeroFutureReturn

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

private theorem high_small_successor (y z a b : Nat)
    (hy : y ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (highY : (y + a) / 10 = 1)
    (highZ : (z + b) / 10 = 1)
    (he : z = y % 10 + (y + a) % 10)
    (small : z % 10 + (z + b) % 10 ≤ 9) :
    y = 9 ∨ (14 ≤ y ∧ y ≤ 17) := by
  have ylo : 9 ≤ y := by
    clear highZ he small
    omega
  by_cases y9 : y = 9
  · exact Or.inl y9
  · have y10 : 10 ≤ y := by omega
    have balance : z + 20 = 2 * y + a := by
      clear highZ small
      omega
    have zlo : 9 ≤ z := by
      clear highY he balance small
      omega
    have zhi : z ≤ 14 := by
      clear hy ha highY he balance ylo y10 y9
      by_cases z9 : z = 9
      · omega
      · have z10 : 10 ≤ z := by omega
        omega
    exact Or.inr ⟨by omega,by omega⟩

private theorem growing_eighteen_support (q y alpha beta : Nat)
    (hq : q ≤ 18) (ha : alpha ≤ 1) (hb : beta ≤ 1)
    (hcut : alpha = (q + beta) / 10)
    (he : y = (q + 1) % 10 + (18 + alpha) % 10)
    (hy : y = 9 ∨ (14 ≤ y ∧ y ≤ 17)) :
    q = 0 ∨ (5 ≤ q ∧ q ≤ 9) ∨ (14 ≤ q ∧ q ≤ 17) := by
  have choices : q ≤ 8 ∨ q = 9 ∨ 10 ≤ q := by omega
  rcases choices with small | nine | large
  · have alpha0 : alpha = 0 := by
      clear he hy
      omega
    have ey : y = q + 9 := by
      rw [alpha0] at he
      omega
    rcases hy with y9 | upper
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · have alpha1 : alpha = 1 := by
      clear he hy
      omega
    have ey : y = q := by
      rw [alpha1] at he
      omega
    rcases hy with y9 | upper
    · omega
    · exact Or.inr (Or.inr ⟨by omega,by omega⟩)

def ZeroReturnFrame (q : Nat → Nat) (L i : Nat) : Prop :=
  (q i = 9 ∨ q i = 18) ∧
  (q i = 9 → carry q i = 0 ∧ carry q (L - i) = 0) ∧
  nextColumns q L i = 9 ∧ carry (nextColumns q L) i = 0 ∧
  carry (nextColumns (nextColumns q L) (L + 1)) i = 0 ∧
  carry (nextColumns q L) ((L + 1) - (i + 1)) = 1 ∧
  carry (nextColumns (nextColumns q L) (L + 1)) ((L + 1) - (i + 1)) = 1

theorem zero_return_frame_not_standard (q : Nat → Nat) (L i : Nat)
    (hFrame : ZeroReturnFrame q L i) :
    ¬ P196.Research.FutureNineFrame.Frame q L i := by
  intro hOld
  have zero : carry q (L - i) = 0 := (hFrame.2.1 hOld.1).2
  have one : carry q (L - i) = 1 := hOld.2.2.1
  exact (by decide : (0 : Nat) ≠ 1) (zero.symm.trans one)

theorem zero_return_frame_next_support (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i + 2 < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hFrame : ZeroReturnFrame q L i) :
    (q i = 9 → q (i + 1) = 0 ∨ (5 ≤ q (i + 1) ∧ q (i + 1) ≤ 8)) ∧
    (q i = 18 → q (i + 1) = 0 ∨ (5 ≤ q (i + 1) ∧ q (i + 1) ≤ 9) ∨
      (14 ≤ q (i + 1) ∧ q (i + 1) ≤ 17)) ∧
    (q (i + 1) = 0 → ZeroReturnFrame q L (i + 2)) := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  obtain ⟨qi,hNine,bi,bl,cl,bh1,ch1⟩ := hFrame
  change B i = 9 at bi
  change carry B i = 0 at bl
  change carry C i = 0 at cl
  change carry B ((L + 1) - (i + 1)) = 1 at bh1
  change carry C ((L + 1) - (i + 1)) = 1 at ch1
  have hC : Admissible (L + 1) C := by
    simpa only [C,nextWidth,hB0,if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have hi0 : i < L := by omega
  have hi1 : i + 1 < L := by omega
  have hiB : i < L + 1 := Nat.lt.step hi0
  have hi1B : i + 1 < L + 1 := Nat.lt.step hi1
  have ci : C i = 9 := by
    simpa only [bi,bl,bh1,Nat.reduceAdd,Nat.reduceMod] using row_ng B (L + 1) i hB hiB hB0
  have bl1 : carry B (i + 1) = 0 := by rw [row_low B i,bi,bl]
  have cl1 : carry C (i + 1) = 0 := by rw [row_low C i,ci,cl]
  have bb2 := row_bit B (L + 1) ((L + 1) - (i + 2)) hB (Nat.sub_le _ _)
  have cb2 := row_bit C (L + 1) ((L + 1) - (i + 2)) hC (Nat.sub_le _ _)
  have highB : (B (i + 1) + carry B ((L + 1) - (i + 2))) / 10 = 1 := by
    simpa only [Nat.add_assoc,bh1] using (row_high B (L + 1) (i + 1) hB hi1B).symm
  have highC : (C (i + 1) + carry C ((L + 1) - (i + 2))) / 10 = 1 := by
    simpa only [Nat.add_assoc,ch1] using (row_high C (L + 1) (i + 1) hC hi1B).symm
  have ce : C (i + 1) = B (i + 1) % 10 +
      (B (i + 1) + carry B ((L + 1) - (i + 2))) % 10 := by
    simpa only [Nat.add_assoc,bl1,Nat.add_zero] using row_ng B (L + 1) (i + 1) hB hi1B hB0
  have de : C (i + 1) % 10 +
      (C (i + 1) + carry C ((L + 1) - (i + 2))) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) (i + 1) hC hi1B hC0
    simp only [Nat.add_assoc,cl1,Nat.add_zero] at he
    rw [← he]
    exact hsmall (i + 1) hi1B
  have profile := high_small_successor _ _ _ _ (hB.2.2.1 (i + 1) hi1B) bb2 cb2 highB highC ce de
  have qb1 := row_bit q L (L - (i + 1)) hq (Nat.sub_le _ _)
  have qb2 := row_bit q L (L - (i + 2)) hq (Nat.sub_le _ _)
  have qcut : carry q (L - (i + 1)) = (q (i + 1) + carry q (L - (i + 2))) / 10 := by
    simpa only [Nat.add_assoc] using row_high q L (i + 1) hq hi1
  have nineData : q i = 9 → q (i + 1) = 0 ∨ (5 ≤ q (i + 1) ∧ q (i + 1) ≤ 8) := by
    intro q9
    obtain ⟨ql0,qh0⟩ := hNine q9
    have qh1 : carry q (L - (i + 1)) = 0 := by
      have he := row_high q L i hq hi0
      rw [q9,qh0] at he
      omega
    have ql1 : carry q (i + 1) = 0 := by rw [row_low q i,q9,ql0]
    have nextSmall : q (i + 1) < 10 := by
      have he := qcut
      rw [qh1] at he
      omega
    have bn : B (i + 1) = q (i + 1) + 9 := by
      simpa only [ql1,q9,qh1,Nat.add_zero,Nat.reduceMod,Nat.mod_eq_of_lt nextSmall] using
        row_grow q L i hq hi1 hg
    rcases profile with nine | upper
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega,by omega⟩
  have eighteenData : q i = 18 → q (i + 1) = 0 ∨
      (5 ≤ q (i + 1) ∧ q (i + 1) ≤ 9) ∨ (14 ≤ q (i + 1) ∧ q (i + 1) ≤ 17) := by
    intro q18
    have bit := row_bit q L i hq (Nat.le_of_lt hi0)
    have ql1 : carry q (i + 1) = 1 := by
      have he := row_low q i
      rw [q18] at he
      omega
    have bn : B (i + 1) = (q (i + 1) + 1) % 10 +
        (18 + carry q (L - (i + 1))) % 10 := by
      simpa only [ql1,q18] using row_grow q L i hq hi1 hg
    exact growing_eighteen_support _ _ _ _ (hq.2.2.1 (i + 1) hi1) qb1 qb2 qcut bn profile
  refine ⟨nineData,eighteenData,?_⟩
  intro qzero
  have qh1 : carry q (L - (i + 1)) = 0 := by
    rw [qzero,Nat.zero_add] at qcut
    exact qcut.trans (Nat.div_eq_of_lt (by omega))
  have bn : B (i + 1) = 9 := by
    rcases qi with q9 | q18
    · have ql1 : carry q (i + 1) = 0 := by rw [row_low q i,q9,(hNine q9).1]
      simpa only [qzero,ql1,q9,qh1,Nat.reduceAdd,Nat.reduceMod] using row_grow q L i hq hi1 hg
    · have bit := row_bit q L i hq (Nat.le_of_lt hi0)
      have ql1 : carry q (i + 1) = 1 := by
        have he := row_low q i
        rw [q18] at he
        omega
      simpa only [qzero,ql1,q18,qh1,Nat.reduceAdd,Nat.reduceMod] using row_grow q L i hq hi1 hg
  have returned := future_zero_with_nine_double_high q L (i + 1) hq hB
    (by simpa only [Nat.add_assoc] using hi) hg hB0 qzero bn bh1 ch1 bl1 cl1
  have returned' :
      ((q (i + 2) = 9 ∧ carry q (L - (i + 2)) = 0 ∧ carry q (L - (i + 3)) = 0) ∨
       (q (i + 2) = 18 ∧ carry q (L - (i + 2)) = 1)) ∧
      B (i + 2) = 9 ∧ C (i + 2) = 9 ∧ carry B (i + 2) = 0 ∧ carry C (i + 2) = 0 ∧
      carry B ((L + 1) - (i + 2)) = 1 ∧ carry C ((L + 1) - (i + 2)) = 1 ∧
      carry B ((L + 1) - (i + 3)) = 1 ∧ carry C ((L + 1) - (i + 3)) = 1 ∧
      carry q (i + 2) = 0 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using returned
  obtain ⟨qports,bnext,_cnext,blnext,clnext,_bhnext,_chnext,bhafter,chafter,qlnext⟩ := returned'
  have choices : q (i + 2) = 9 ∨ q (i + 2) = 18 := by
    rcases qports with nine | eighteen
    · exact Or.inl nine.1
    · exact Or.inr eighteen.1
  refine ⟨choices,?_,bnext,blnext,clnext,?_,?_⟩
  · intro q9
    rcases qports with nine | eighteen
    · exact ⟨qlnext,nine.2.1⟩
    · exact False.elim ((by decide : (9 : Nat) ≠ 18) (q9.symm.trans eighteen.1))
  · simpa only [Nat.add_assoc,Nat.reduceAdd] using bhafter
  · simpa only [Nat.add_assoc,Nat.reduceAdd] using chafter

theorem same_u26_nine_one_nine_zero_return_recurrence
    (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    (((((((
    (
    (
    (
    (
    (
    (
    (
    (
    P 25 = 11 ∧ 31 ≤ V ∧ 33 ≤ L ∧ P 28 = 9 ∧ P 29 = 9 ∧ Q U L 29 = 16 ∧
    Matched A V 29 3 ∧ U 30 = 12 ∧ P 30 = 2 ∧ A 30 = 9 ∧
    carry A (V - 29) = 1 ∧ carry A (V - 30) = 0 ∧ carry A (V - 31) = 0 ∧
    carry A 31 = 1 ∧ T U L 30 = 4 ∧ carry U (L - 31) = 0 ∧
    carry U 30 = 0 ∧ carry (T U L) 30 = 0 ∧ carry (R U L) 30 = 1 ∧
    SixteenExitRows (R U L 30) (Q U L 30)
      (carry (T U L) (L - 31)) (carry (R U L) (L - 31))) ∧
    ((R U L 30 = 8 ∧ Q U L 30 = 18 ∧
       carry (T U L) (L - 31) = 0 ∧ carry (R U L) (L - 31) = 1) ∨
     (R U L 30 = 9 ∧ Q U L 30 = 9 ∧
       carry (T U L) (L - 31) = 1 ∧ carry (R U L) (L - 31) = 0))) ∧
    (3 ≤ U 31 ∧ U 31 ≤ 9 ∧ carry P 31 = 0 ∧
     (Q U L 30 = 18 → U 31 = 3 ∨ U 31 = 4 ∨ U 31 = 9) ∧
     (Q U L 30 = 9 → U 31 = 4 ∨ U 31 = 5 ∨ U 31 = 6 ∨ U 31 = 9) ∧
     ((V = 31 ∧ L = 33 ∧ U 31 = 3 ∧ P 31 = 10) ∨
      (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
        Matched A V 31 (A 31))) ∧
     (Q U L 30 = 9 → 33 ≤ V ∧ 35 ≤ L))) ∧
    (Q U L 30 = 9 → Q U L 31 = 9 →
      carry (Q U L) 31 = 1 ∧
      nextColumns (Q U L) L 31 = (9 + carry (Q U L) (L - 31)) % 10 ∧
      carry (nextColumns (Q U L) L) 31 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 31 = 1 ∧
      Q U L 32 ≠ 3 ∧ Q U L 32 ≠ 8 ∧ Q U L 32 ≠ 12 ∧ Q U L 32 ≠ 17 ∧
      (Q U L 32 = 9 →
        carry (Q U L) 32 = 1 ∧
        carry (Q U L) (L - 32) = carry (Q U L) (L - 31) ∧
        nextColumns (Q U L) L 32 = (9 + carry (Q U L) (L - 31)) % 10 ∧
        carry (nextColumns (Q U L) L) 32 = 0 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 32 =
          1 - carry (Q U L) (L - 31)))) ∧
    (Q U L 30 = 18 → EighteenNextRows (U 31) (T U L 31) (R U L 31) (Q U L 31)
      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)))) ∧
    (33 ≤ V ∧ 35 ≤ L ∧ A 31 + 3 = U 31 ∧ P 31 = A 31 + 10 ∧
      Matched A V 31 (A 31))) ∧
    (Q U L 30 = 9 → NineNextRows (U 31) (T U L 31) (R U L 31) (Q U L 31)
      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)))) ∧
    (Q U L 30 = 9 →
      1 ≤ A 31 ∧ A 31 ≤ 6 ∧ A 31 ≤ P 32 ∧ P 32 ≤ A 31 + 10 ∧
      A 31 ≤ U 32 ∧ U 32 ≤ A 31 + 9 ∧
      (Matched A V 32 (P 32 - A 31) ∨
       (A 32 = 9 ∧ P 32 = A 31 + 10 ∧ U 32 = 2 * A 31 + 2 ∧
        carry A (V - 32) = 1 ∧ carry A (V - 33) = 1 ∧ carry A 33 = 0)) ∧
      ((carry U (L - 32) = 1 ∨ U 31 = 9) →
        Matched A V 32 (P 32 - A 31) ∧ 34 ≤ V ∧ 36 ≤ L))) ∧
    (Q U L 30 = 9 → U 31 = 9 →
      A 31 = 6 ∧ P 31 = 16 ∧ 34 ≤ V ∧ 36 ≤ L ∧ carry (Q U L) 32 = 1 ∧
      NineReturnRows (U 32) (T U L 32) (R U L 32) (Q U L 32)
        (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33)) ∧
      (U 32 = 6 → P 32 = 9 ∧ Matched A V 32 3 ∧ carry P (W - 32) = 0) ∧
      (U 32 = 9 → P 32 = 11 ∧ Matched A V 32 5 ∧ carry P (W - 32) = 1))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → Q U L 33 ≠ 9)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      12 ≤ U 33 ∧ U 33 ≤ 14 ∧ U 33 = P 33 + 10 ∧
      carry P 33 = 1 ∧ carry P (W - 33) = 0 ∧
      ((U 33 = 12 ∧ P 33 = 2 ∧ A 33 = 9 ∧
          carry A (V - 32) = 1 ∧ carry A (V - 33) = 0 ∧
          carry A (V - 34) = 0 ∧ carry A 34 = 1) ∨
       (U 33 = 13 ∧ P 33 = 3 ∧ A 33 = 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L) ∨
       (U 33 = 14 ∧ P 33 = 4 ∧ A 33 = 1 + 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      carry (nextColumns (Q U L) L) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (Q U L) L) 33 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 33 = 0 ∧
      (Q U L 33 = 0 ∨ (5 ≤ Q U L 33 ∧ Q U L 33 ≤ 8) ∨
        (14 ≤ Q U L 33 ∧ Q U L 33 ≤ 17)) ∧
      EighteenFutureRows (U 33) (T U L 33) (R U L 33) (Q U L 33)
        (carry U (L - 34)) (carry (T U L) (L - 34)) (carry (R U L) (L - 34)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      Q U L 33 ≠ 5 ∧ 35 ≤ V ∧ 37 ≤ L ∧
      (U 33 = 12 → Q U L 33 = 0 ∧ P 33 = 2 ∧ carry P 34 = 0 ∧
        U 34 = P 34 % 10 + 2 + carry P (W - 34) ∧ U 34 ≤ 12))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (U 34 = 4 ∨ U 34 = 5 ∨ U 34 = 6 ∨ U 34 = 9) ∧
      A 34 + 3 = U 34 ∧ P 34 = A 34 + 10 ∧ Matched A V 34 (A 34) ∧
      36 ≤ V ∧ 38 ≤ L ∧ carry U 34 = 1 ∧ carry (T U L) 34 = 0 ∧
      carry (R U L) 34 = 1 ∧ carry P (W - 34) = 1 ∧ carry A 35 = 0 ∧ carry P 35 = 1)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      (Q U L 34 = 9 ∨ Q U L 34 = 18) ∧ carry (Q U L) 34 = 0 ∧
      nextColumns (Q U L) L 34 = 9 ∧
      nextColumns (nextColumns (Q U L) L) (L + 1) 34 = 9 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 35) = 1 ∧
      carry (nextColumns (Q U L) L) 34 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 34 = 0 ∧
      ZeroFutureReturnRows (U 34) (T U L 34) (R U L 34) (Q U L 34)
        (carry U (L - 35)) (carry (T U L) (L - 35)) (carry (R U L) (L - 35)) ∧
      (Q U L 34 = 9 → carry (Q U L) (L - 34) = 0 ∧ carry (Q U L) (L - 35) = 0) ∧
      (Q U L 34 = 18 → carry (Q U L) (L - 34) = 1))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      ZeroReturnFrame (Q U L) L 34 ∧
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 34 ∧
      (Q U L 34 = 9 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 8)) ∧
      (Q U L 34 = 18 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 9) ∨
        (14 ≤ Q U L 35 ∧ Q U L 35 ≤ 17)) ∧
      (Q U L 35 = 0 → ZeroReturnFrame (Q U L) L 36 ∧
        (Q U L 36 = 9 ∨ Q U L 36 = 18))) := by
  have current := same_u26_nine_one_nine_zero_future_return
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU
    hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25
    hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen u33twelve
  obtain ⟨_uChoices,_au,_pa,_matched,_v36,l38,_ul341,_tl340,_rl341,_ph341,_al350,_pl351⟩ :=
    current.1.2 q30nine u31nine q32eighteen u33twelve
  obtain ⟨qSupport,ql340,b349,_c349,bh351,ch351,bl340,cl340,_rows,qNine,_qEighteen⟩ :=
    current.2 q30nine u31nine q32eighteen u33twelve
  clear current _rows
  have frame : ZeroReturnFrame (Q U L) L 34 :=
    ⟨qSupport,(fun q9 => ⟨ql340,(qNine q9).1⟩),b349,bl340,cl340,bh351,ch351⟩
  have incompatible := zero_return_frame_not_standard (Q U L) L 34 frame
  have next := zero_return_frame_next_support (Q U L) L 34 hQ hB (by omega)
    hcQ hcB hcC hsmall frame
  change (Q U L 34 = 9 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 8)) ∧
    (Q U L 34 = 18 → Q U L 35 = 0 ∨ (5 ≤ Q U L 35 ∧ Q U L 35 ≤ 9) ∨
      (14 ≤ Q U L 35 ∧ Q U L 35 ≤ 17)) ∧
    (Q U L 35 = 0 → ZeroReturnFrame (Q U L) L 36) at next
  refine ⟨frame,incompatible,next.1,next.2.1,?_⟩
  intro q350
  have returned := next.2.2 q350
  exact ⟨returned,returned.1⟩

#print axioms zero_return_frame_not_standard
#print axioms zero_return_frame_next_support
#print axioms same_u26_nine_one_nine_zero_return_recurrence
end P196.Research.NormalSixteenZeroReturnRecurrence
