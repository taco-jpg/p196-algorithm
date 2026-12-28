import NormalSixteenFiveNextPorts

namespace P196.Research.NormalSixteenFiveUpperFour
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

open P196.Research.NormalSixteenZeroReturnRecurrence

open P196.Research.NormalSixteenZeroSuccessorAncestors

open P196.Research.NormalSixteenZeroNextNineExclusion

open P196.Research.NormalSixteenEighteenReturnSuccessor

open P196.Research.NormalSixteenEighteenFiveReturn

open P196.Research.NormalSixteenFiveNextPorts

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

private theorem bit_cases (b : Nat) (hb : b≤1) : b=0 ∨ b=1 := by omega
private theorem bounded_eighteen_cases (q : Nat) (hq : q ≤ 18) :
    q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨
    q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨
    q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 := by omega

private theorem nine_cut_scalar (a : Nat) (ha : a ≤ 1) :
    (9 + a) / 10 = a := by
  rcases bit_cases a ha with rfl | rfl <;> decide

private theorem nine_one_carry_future_scalar (q beta e f y b z w : Nat)
    (hq : q ≤ 18) (hb : beta ≤ 1) (he : e ≤ 1) (hf : f ≤ 1)
    (high : (q + beta) / 10 = 1)
    (ey : y = q % 10) (eb : b = (y + e) / 10)
    (ez : z = (9 + b) % 10)
    (ew : w = (y + 1) % 10 + (y + e) % 10)
    (small : (w + (z + 1) / 10) % 10 + (w + f) % 10 ≤ 9) :
    (q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 14 ∨ q = 15 ∨ q = 16) ∧
    (q = 9 → y = 9 ∧ (z + 1) / 10 = 1 - e) := by
  subst y
  subst b
  subst z
  subst w
  rcases bounded_eighteen_cases q hq with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit_cases beta hb with rfl | rfl <;>
    rcases bit_cases e he with rfl | rfl <;>
    rcases bit_cases f hf with rfl | rfl <;>
    simp at high small ⊢

theorem nine_with_next_carry_one_support (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i + 1 < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (qi : q i = 9) (ql : carry q i = 0) (qh : carry q (L - i) = 1)
    (bi : nextColumns q L i = 9)
    (bl : carry (nextColumns q L) i = 1)
    (cl : carry (nextColumns (nextColumns q L) (L + 1)) i = 1) :
    (q (i + 1) = 9 ∨ q (i + 1) = 10 ∨ q (i + 1) = 11 ∨
      q (i + 1) = 14 ∨ q (i + 1) = 15 ∨ q (i + 1) = 16) ∧
    carry (nextColumns q L) (i + 1) = 1 ∧
    (q (i + 1) = 9 → carry q (L - (i + 1)) = 1 ∧
      nextColumns q L (i + 1) = 9 ∧
      carry (nextColumns (nextColumns q L) (L + 1)) (i + 1) =
        1 - carry (nextColumns q L) ((L + 1) - (i + 2)) ∧
      (carry (nextColumns q L) ((L + 1) - (i + 2)) = 1 →
        P196.Research.FutureNineFrame.Frame q L (i + 1))) := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  change B i = 9 at bi
  change carry B i = 1 at bl
  change carry C i = 1 at cl
  have hC : Admissible (L + 1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L + 1) hB
  have hi1 : i + 1 < L + 1 := Nat.lt.step hi
  have qb1 := row_bit q L (L - (i + 1)) hq (Nat.sub_le _ _)
  have qb2 := row_bit q L (L - (i + 2)) hq (Nat.sub_le _ _)
  have eb2 := row_bit B (L + 1) ((L + 1) - (i + 2)) hB (Nat.sub_le _ _)
  have fb2 := row_bit C (L + 1) ((L + 1) - (i + 2)) hC (Nat.sub_le _ _)
  have qh1 : carry q (L - (i + 1)) = 1 := by
    have he := row_high q L i hq (by omega)
    rw [qh,qi,nine_cut_scalar _ qb1] at he
    exact he.symm
  have high : (q (i + 1) + carry q (L - (i + 2))) / 10 = 1 := by
    have he := row_high q L (i + 1) hq hi
    simpa only [Nat.add_assoc,qh1] using he.symm
  have ql1 : carry q (i + 1) = 0 := by rw [row_low q i,qi,ql]
  have ey : B (i + 1) = q (i + 1) % 10 := by
    simpa only [qi,ql1,qh1,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using row_grow q L i hq hi hg
  have eb : carry B ((L + 1) - (i + 1)) =
      (B (i + 1) + carry B ((L + 1) - (i + 2))) / 10 := by
    simpa only [Nat.add_assoc] using row_high B (L + 1) (i + 1) hB hi1
  have ez : C i = (9 + carry B ((L + 1) - (i + 1))) % 10 := by
    simpa only [bi,bl,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using row_ng B (L + 1) i hB (by omega) hB0
  have bl1 : carry B (i + 1) = 1 := by rw [row_low B i,bi,bl]
  have cl1 : carry C (i + 1) = (C i + 1) / 10 := by rw [row_low C i,cl]
  have ew : C (i + 1) = (B (i + 1) + 1) % 10 +
      (B (i + 1) + carry B ((L + 1) - (i + 2))) % 10 := by
    simpa only [Nat.add_assoc,bl1] using row_ng B (L + 1) (i + 1) hB hi1 hB0
  have small : (C (i + 1) + (C i + 1) / 10) % 10 +
      (C (i + 1) + carry C ((L + 1) - (i + 2))) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) (i + 1) hC hi1 hC0
    simp only [Nat.add_assoc,cl1] at he
    rw [← he]
    exact hsmall (i + 1) hi1
  have scalar := nine_one_carry_future_scalar _ _ _ _ _ _ _ _
    (hq.2.2.1 (i + 1) hi) qb2 eb2 fb2 high ey eb ez ew small
  refine ⟨scalar.1,bl1,?_⟩
  intro qnine
  obtain ⟨bnext,clratio⟩ := scalar.2 qnine
  have clnext : carry C (i + 1) = 1 - carry B ((L + 1) - (i + 2)) :=
    cl1.trans clratio
  refine ⟨qh1,bnext,clnext,?_⟩
  intro bback
  refine ⟨qnine,ql1,qh1,bnext,bl1,?_⟩
  rw [clnext,bback]

private theorem four_selected_row (u t r q a b c : Nat)
    (rows : FiveNextRows u t r q a b c) (hu : u = 4) :
    t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  rcases rows with h | h | h | h | h | h | h | h | h | h
  all_goals obtain ⟨urow,trow,rrow,qrow,arow,brow,crow⟩ := h
  all_goals first | omega | exact ⟨trow,rrow,qrow,arow,brow,crow⟩

private theorem four_predecessor_scalar (p : Nat)
    (hp : p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 14) (he : 4 = p % 10) :
    p = 14 := by
  rcases hp with rfl | rfl | rfl | rfl <;> simp at he ⊢

private theorem four_lower_scalar (p n u : Nat)
    (he : u = (p + 1) % 10 + 4 + n) : 4 ≤ u := by omega

private theorem four_next_triple_scalar (u t r q a b c : Nat)
    (hu : 4 ≤ u) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : (u + a) / 10 = 0) (hT : (t + b) / 10 = 0) (hR : (r + c) / 10 = 0)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = (t + 1) % 10 + (t + b) % 10)
    (eq : q = (r + 1) % 10 + (r + c) % 10) :
    u = 4 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 0 := by
  have choices : u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by
    clear hb hc hT hR et er eq
    omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases b hb with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at eq <;> subst q <;>
    simp at hU hT hR ⊢

private theorem upper_four_predecessor_scalar (p n : Nat)
    (hp : p ≤ 18) (hn : n ≤ 1)
    (he : 4 = (p + 1) % 10 + 4 + n) : p = 9 ∧ n = 0 := by omega

private theorem nine_mod_predecessor_scalar (a : Nat) (ha : a ≤ 18)
    (he : 9 = a % 10) : a = 9 := by omega

theorem same_u26_nine_one_nine_five_upper_four
    (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    (((((((((((((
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
        (Q U L 36 = 9 ∨ Q U L 36 = 18)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      AncestorReturnPorts (U 34) (Q U L 34) (U 35) (P 35) (A 34) ∧
      Matched A V 35 (P 35 - A 34) ∧
      37 ≤ V ∧ 39 ≤ L ∧ carry P 36 = 0 ∧ carry P (W - 35) = 0 ∧
      (Q U L 35 = 0 →
        (Q U L 36 = 9 → Q U L 37 = 0 ∨ (5 ≤ Q U L 37 ∧ Q U L 37 ≤ 8)) ∧
        (Q U L 36 = 18 → Q U L 37 = 0 ∨ (5 ≤ Q U L 37 ∧ Q U L 37 ≤ 9) ∨
          (14 ≤ Q U L 37 ∧ Q U L 37 ≤ 17)) ∧
        (Q U L 37 = 0 → ZeroReturnFrame (Q U L) L 38)))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 35 ≠ 9 ∧ U 35 ≠ 9 ∧
      (Q U L 34 = 18 → U 35 = 12 ∧ P 35 = 8 ∧ Matched A V 35 5 ∧
        EighteenReturnNextRows (T U L 35) (R U L 35) (Q U L 35)
          (carry U (L - 36)) (carry (T U L) (L - 36)) (carry (R U L) (L - 36))))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 → Q U L 34 = 18 →
      4 ≤ P 36 ∧ P 36 ≤ 15 ∧ 9 ≤ U 36 ∧ U 36 ≤ 18 ∧
      (Q U L 35 = 0 →
        U 36 = 9 ∧ T U L 36 = 9 ∧ R U L 36 = 9 ∧ Q U L 36 = 9 ∧
        P 36 = 10 ∧ Matched A V 36 5 ∧ 38 ≤ V ∧ 40 ≤ L ∧
        carry P 37 = 1 ∧ carry P (W - 36) = 1 ∧
        carry U 37 = 1 ∧ carry (T U L) 37 = 0 ∧ carry (R U L) 37 = 1 ∧
        carry U (L - 37) = 0 ∧ carry (T U L) (L - 37) = 1 ∧
        carry (R U L) (L - 37) = 0) ∧
      (Q U L 35 = 5 → 14 ≤ U 36))) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      U 36 = 18 ∧ T U L 36 = 17 ∧ R U L 36 = 14 ∧ Q U L 36 = 9 ∧
      P 36 = 9 ∧ Matched A V 36 4 ∧ 38 ≤ V ∧ 40 ≤ L ∧
      carry P 37 = 0 ∧ carry P (W - 36) = 1 ∧ carry P (W - 37) = 1 ∧
      carry U 37 = 1 ∧ carry (T U L) 37 = 1 ∧ carry (R U L) 37 = 1 ∧
      carry U (L - 37) = 0 ∧ carry (T U L) (L - 37) = 0 ∧ carry (R U L) (L - 37) = 0 ∧
      carry (Q U L) 36 = 0 ∧ carry (Q U L) 37 = 0 ∧
      nextColumns (Q U L) L 36 = 14 + carry (Q U L) (L - 36) ∧
      carry (nextColumns (Q U L) L) 36 = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 36 = 0 ∧
      carry (nextColumns (Q U L) L) ((L + 1) - 36) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 36) = 1 ∧
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 36)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      FiveNextRows (U 37) (T U L 37) (R U L 37) (Q U L 37)
        (carry U (L - 38)) (carry (T U L) (L - 38)) (carry (R U L) (L - 38)) ∧
      (U 37 = 0 ∨ U 37 = 1 ∨ U 37 = 4 ∨ U 37 = 9) ∧
      (P 37 = 9 ∨ P 37 = 10 ∨ P 37 = 11 ∨ P 37 = 14) ∧
      (P 37 ≤ 11 → Matched A V 37 (P 37 - 4)) ∧
      (P 37 = 14 → A 37 = 9 ∧ carry A 38 = 0 ∧
        carry A (V - 36) = 0 ∧ carry A (V - 37) = 1 ∧ carry A (V - 38) = 1) ∧
      39 ≤ V ∧ 41 ≤ L ∧ carry P 38 = P 37 / 10 ∧
      carry (nextColumns (Q U L) L) 37 = 1 ∧
      (Q U L 37 = 9 → carry (Q U L) (L - 37) = 1 ∧
        nextColumns (Q U L) L 37 = 9 ∧
        carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 37 = 1) ∧
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 37)) ∧
    (Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → U 33 = 12 →
      Q U L 34 = 18 → Q U L 35 = 5 →
      (Q U L 37 = 9 →
        (Q U L 38 = 9 ∨ Q U L 38 = 10 ∨ Q U L 38 = 11 ∨
          Q U L 38 = 14 ∨ Q U L 38 = 15 ∨ Q U L 38 = 16) ∧
        carry (nextColumns (Q U L) L) 38 = 1 ∧
        (Q U L 38 = 9 → carry (Q U L) (L - 38) = 1 ∧
          nextColumns (Q U L) L 38 = 9 ∧
          carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 38 =
            1 - carry (nextColumns (Q U L) L) ((L + 1) - 39) ∧
          (carry (nextColumns (Q U L) L) ((L + 1) - 39) = 1 →
            P196.Research.FutureNineFrame.Frame (Q U L) L 38))) ∧
      (U 37 = 4 →
        P 37 = 14 ∧ U 38 = 4 ∧ T U L 38 = 9 ∧ R U L 38 = 9 ∧ Q U L 38 = 9 ∧
        carry U 38 = 0 ∧ carry (T U L) 38 = 1 ∧ carry (R U L) 38 = 1 ∧
        carry U (L - 39) = 1 ∧ carry (T U L) (L - 39) = 0 ∧
        carry (R U L) (L - 39) = 0 ∧ P 38 = 9 ∧ A 38 = 9 ∧ carry A 39 = 0 ∧
        carry A (V - 38) = 1 ∧ carry A (V - 39) = 1 ∧ carry P 39 = 1 ∧
        carry P (W - 38) = 0 ∧ carry P (W - 39) = 0 ∧ 40 ≤ V ∧ 42 ≤ L ∧
        U 39 = (P 39 + 1) % 10 + 9 ∧ 9 ≤ U 39)) := by
  have current := same_u26_nine_one_nine_five_next_ports
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen u33twelve q3418 q355
  obtain ⟨_u3618,_t3617,_r3614,_q369,p369,_match36,_v38,_l40,pl370,_ph361,ph371,
    ul371,tl371,rl371,_uh370,_th370,_rh370,_ql360,ql370,_b36,_bl361,_cl360,_bh361,_ch361,_oldFrame⟩ :=
    current.1.2 q30nine u31nine q32eighteen u33twelve q3418 q355
  obtain ⟨rows37,_choicesU,pCases,_normal,upper,v39,l41,pl38,bl371,nineFuture,_notFrame⟩ :=
    current.2 q30nine u31nine q32eighteen u33twelve q3418 q355
  clear current
  constructor
  · intro q379
    obtain ⟨qh371,b379,cl371⟩ := nineFuture q379
    simpa only [Nat.reduceAdd] using
      nine_with_next_carry_one_support (Q U L) L 37 hQ hB (by omega)
        hcQ hcB hcC hsmall q379 ql370 qh371 b379 bl371 cl371
  · intro u374
    obtain ⟨t379,r379,q379,uh380,th380,rh380⟩ :=
      four_selected_row _ _ _ _ _ _ _ rows37 u374
    have emit37 : U 37 = P 37 % 10 := by
      have he := row_grow P W 36 hP (by omega) hGrowP
      rw [hPU 37 (by omega),p369,pl370,ph371] at he
      simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using he
    have p3714 : P 37 = 14 :=
      four_predecessor_scalar _ pCases (u374.symm.trans emit37)
    obtain ⟨a379,al380,_ah360,ah371,ah381⟩ := upper p3714
    have pl381 : carry P 38 = 1 := by simpa only [p3714] using pl38
    have pb38 := row_bit P W (W - 38) hP (Nat.sub_le _ _)
    have emit38 : U 38 = (P 38 + 1) % 10 + 4 + carry P (W - 38) := by
      have he := row_grow P W 37 hP (by omega) hGrowP
      rw [hPU 38 (by omega),p3714,pl381] at he
      have hm : (14 + carry P (W - 38)) % 10 = 4 + carry P (W - 38) := by
        rcases bit_cases _ pb38 with h | h <;> rw [h]
      simpa only [hm,Nat.add_assoc] using he
    have u38lower := four_lower_scalar _ _ _ emit38
    have ul380 : carry U 38 = 0 := by rw [row_low U 37,u374,ul371]
    have tl381 : carry (T U L) 38 = 1 := by rw [row_low (T U L) 37,t379,tl371]
    have rl381 : carry (R U L) 38 = 1 := by rw [row_low (R U L) 37,r379,rl371]
    have ub39 := row_bit U L (L - 39) hU (Nat.sub_le _ _)
    have tb39 := row_bit (T U L) L (L - 39) hT (Nat.sub_le _ _)
    have rb39 := row_bit (R U L) L (L - 39) hR (Nat.sub_le _ _)
    have highU : (U 38 + carry U (L - 39)) / 10 = 0 := by
      simpa only [uh380] using (row_high U L 38 hU (by omega)).symm
    have highT : (T U L 38 + carry (T U L) (L - 39)) / 10 = 0 := by
      simpa only [th380] using (row_high (T U L) L 38 hT (by omega)).symm
    have highR : (R U L 38 + carry (R U L) (L - 39)) / 10 = 0 := by
      simpa only [rh380] using (row_high (R U L) L 38 hR (by omega)).symm
    have et : T U L 38 = U 38 % 10 + (U 38 + carry U (L - 39)) % 10 := by
      simpa only [ul380,Nat.add_zero] using row_ng U L 38 hU (by omega) hcU
    have er : R U L 38 = (T U L 38 + 1) % 10 + (T U L 38 + carry (T U L) (L - 39)) % 10 := by
      simpa only [tl381] using row_ng (T U L) L 38 hT (by omega) hcT
    have eq : Q U L 38 = (R U L 38 + 1) % 10 + (R U L 38 + carry (R U L) (L - 39)) % 10 := by
      simpa only [rl381] using row_ng (R U L) L 38 hR (by omega) hcR
    obtain ⟨u384,t389,r389,q389,uh391,th390,rh390⟩ :=
      four_next_triple_scalar _ _ _ _ _ _ _ u38lower ub39 tb39 rb39
        highU highT highR et er eq
    obtain ⟨p389,ph380⟩ := upper_four_predecessor_scalar _ _
      (hP.2.2.1 38 (by omega)) pb38 (u384.symm.trans emit38)
    have emitA38 : P 38 = A 38 % 10 := by
      have he := row_grow A V 37 hA (by omega) hGrowA
      rw [hAP 38 (by omega),a379,al380,ah381] at he
      simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using he
    have a389 : A 38 = 9 := nine_mod_predecessor_scalar _
      (hA.2.2.1 38 (by omega)) (p389.symm.trans emitA38)
    have ab39 := row_bit A V (V - 39) hA (Nat.sub_le _ _)
    have ah391 : carry A (V - 39) = 1 := by
      have he := row_high A V 38 hA (by omega)
      rw [ah381,a389,nine_cut_scalar _ ab39] at he
      exact he.symm
    have al390 : carry A 39 = 0 := by rw [row_low A 38,a389,al380]
    have pl391 : carry P 39 = 1 := by rw [row_low P 38,p389,pl381]
    have pb39 := row_bit P W (W - 39) hP (Nat.sub_le _ _)
    have ph390 : carry P (W - 39) = 0 := by
      have he := row_high P W 38 hP (by omega)
      rw [ph380,p389,nine_cut_scalar _ pb39] at he
      exact he.symm
    have v40 : 40 ≤ V := by
      by_cases veq : V = 39
      · rw [veq] at hGrowA
        exact False.elim ((by decide : (0 : Nat) ≠ 1) (al390.symm.trans hGrowA))
      · omega
    have emit39 : U 39 = (P 39 + 1) % 10 + 9 := by
      have he := row_grow P W 38 hP (by omega) hGrowP
      rw [hPU 39 (by omega),p389,pl391,ph390] at he
      exact he
    have lower39 : 9 ≤ U 39 := by
      rw [emit39]
      exact Nat.le_add_left 9 _
    exact ⟨p3714,u384,t389,r389,q389,ul380,tl381,rl381,uh391,th390,rh390,
      p389,a389,al390,ah381,ah391,pl391,ph380,ph390,v40,by omega,emit39,lower39⟩


#print axioms nine_with_next_carry_one_support
#print axioms same_u26_nine_one_nine_five_upper_four
end P196.Research.NormalSixteenFiveUpperFour
