import NormalSixteenZeroSuccessorAncestors

namespace P196.Research.NormalSixteenZeroNextNineExclusion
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
private theorem eighteen_high (a : Nat) (ha : a≤1) : (18+a)/10=1 := by omega
private theorem nine_high_one (a : Nat) (ha : a≤1) (hh : 1=(9+a)/10) : a=1 := by omega
private theorem eighteen_growth_forces_one (a b y : Nat) (ha : a≤1) (hb : b≤1)
    (hy : y=(18+a)%10) (hh : 1=(y+b)/10) : a=1 ∧ y=9 := by
  rcases bit_cases a ha with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hy <;> subst y <;> omega

private theorem finite_eighteen : ∀ (q : Fin 19) (a b : Fin 2),
    (q.val+a.val)/10=1 → ((q.val+1)%10+b.val)/10=1 → q.val=18 := by decide

private theorem last_eighteen (q a b : Nat) (hq : q≤18) (ha : a≤1) (hb : b≤1)
    (hh : 1=(q+a)/10) (hy : 1=((q+1)%10+b)/10) : q=18 :=
  finite_eighteen ⟨q,Nat.lt_succ_of_le hq⟩ ⟨a,Nat.lt_succ_of_le ha⟩
    ⟨b,Nat.lt_succ_of_le hb⟩ hh.symm hy.symm

private theorem high_one_zero_low_not_eighteen (r c : Nat)
    (hr : r ≤ 18) (hc : c ≤ 1) (hRh : (r + c) / 10 = 1) :
    r % 10 + (r + c) % 10 ≠ 18 := by
  omega

theorem eighteen_nine_with_high_B_forces_eighteen (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i + 2 < L) (hg : carry q L = 1)
    (hqi : q i = 18) (hqn : q (i + 1) = 9)
    (hBh : carry (nextColumns q L) ((L + 1) - (i + 1)) = 1) :
    q (i + 2) = 18 := by
  let B := nextColumns q L
  change Admissible (L + 1) B at hB
  change carry B ((L + 1) - (i + 1)) = 1 at hBh
  have hi0 : i < L := by omega
  have hi1 : i + 1 < L := by omega
  have hi1B : i + 1 < L + 1 := Nat.lt.step hi1
  have hi2B : i + 2 < L + 1 := Nat.lt.step hi
  have qli := row_bit q L i hq (Nat.le_of_lt hi0)
  have ql1 : carry q (i + 1) = 1 := by
    have he := row_low q i
    rw [hqi] at he
    exact he.trans (eighteen_high _ qli)
  have ql2 : carry q (i + 2) = 1 := by
    simpa only [Nat.add_assoc,hqn,ql1] using row_low q (i + 1)
  have qb1 := row_bit q L (L - (i + 1)) hq (Nat.sub_le _ _)
  have qb2 := row_bit q L (L - (i + 2)) hq (Nat.sub_le _ _)
  have bb2 := row_bit B (L + 1) ((L + 1) - (i + 2)) hB (Nat.sub_le _ _)
  have bn : B (i + 1) = (18 + carry q (L - (i + 1))) % 10 := by
    simpa only [hqi,hqn,ql1,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using
      row_grow q L i hq hi1 hg
  have bcut : 1 = (B (i + 1) + carry B ((L + 1) - (i + 2))) / 10 := by
    simpa only [Nat.add_assoc,hBh] using row_high B (L + 1) (i + 1) hB hi1B
  obtain ⟨qh1,b1⟩ := eighteen_growth_forces_one _ _ _ qb1 bb2 bn bcut
  have bh2 : carry B ((L + 1) - (i + 2)) = 1 := by
    rw [b1] at bcut
    exact nine_high_one _ bb2 bcut
  have qh2 : carry q (L - (i + 2)) = 1 := by
    have he : 1 = (9 + carry q (L - (i + 2))) / 10 := by
      simpa only [Nat.add_assoc,qh1,hqn] using row_high q L (i + 1) hq hi1
    exact nine_high_one _ qb2 he
  have b2 : B (i + 2) = (q (i + 2) + 1) % 10 := by
    simpa only [Nat.add_assoc,hqn,ql2,qh2,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using
      row_grow q L (i + 1) hq (by simpa only [Nat.add_assoc] using hi) hg
  have qcut : 1 = (q (i + 2) + carry q (L - (i + 3))) / 10 := by
    simpa only [Nat.add_assoc,qh2] using row_high q L (i + 2) hq hi
  have highB : 1 = ((q (i + 2) + 1) % 10 +
      carry B ((L + 1) - (i + 3))) / 10 := by
    simpa only [Nat.add_assoc,bh2,b2] using row_high B (L + 1) (i + 2) hB hi2B
  exact last_eighteen _ _ _ (hq.2.2.1 (i + 2) hi)
    (row_bit q L (L - (i + 3)) hq (Nat.sub_le _ _))
    (row_bit B (L + 1) ((L + 1) - (i + 3)) hB (Nat.sub_le _ _)) qcut highB

def EighteenReturnNextRows (t r q a b c : Nat) : Prop :=
  (t = 4 ∧ r = 10 ∧ q = 0 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
  (t = 5 ∧ r = 12 ∧ q = 5 ∧ a = 1 ∧ b = 1 ∧ c = 1)

private theorem selected_current_eighteen (u t r a b c : Nat)
    (h : ZeroFutureReturnRows u t r 18 a b c) :
    u = 6 ∧ t = 14 ∧ r = 8 ∧ a = 1 ∧ b = 0 ∧ c = 1 := by
  unfold ZeroFutureReturnRows at h
  omega

private theorem eighteen_next_scalar (u t r q a b c : Nat)
    (hu : u = 9 ∨ u = 12) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : (u + a) / 10 = 1) (hT : (t + b) / 10 = 0)
    (hR : (r + c) / 10 = 1)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = (t + 1) % 10 + (t + b) % 10)
    (eq : q = r % 10 + (r + c) % 10)
    (hQ : q = 0 ∨ (5 ≤ q ∧ q ≤ 9) ∨ (14 ≤ q ∧ q ≤ 17)) :
    (q = 9 → r = 9 ∧ c = 1) ∧
    (u = 9 → q = 9) ∧
    (q ≠ 9 → u = 12 ∧ EighteenReturnNextRows t r q a b c) := by
  rcases hu with rfl | rfl
  all_goals rcases bit_cases a ha with rfl | rfl
  all_goals rcases bit_cases b hb with rfl | rfl
  all_goals rcases bit_cases c hc with rfl | rfl
  all_goals subst t; subst r; subst q; simp [EighteenReturnNextRows] at hU hT hR hQ ⊢

theorem same_u26_nine_one_nine_zero_next_excludes_nine
    (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    (((((((((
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
          (carry U (L - 36)) (carry (T U L) (L - 36)) (carry (R U L) (L - 36)))) := by
  have current := same_u26_nine_one_nine_zero_successor_ancestors
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU
    hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25
    hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen u33twelve
  obtain ⟨ports,match35,_v37,l39,_pl36,_ph35,_future⟩ :=
    current.2 q30nine u31nine q32eighteen u33twelve
  obtain ⟨frame34,_notStandard,nextNine,nextEighteen,_returnZero⟩ :=
    current.1.2 q30nine u31nine q32eighteen u33twelve
  obtain ⟨_qSupport,_ql34,_b34,_c34,_bh35,_ch35,_bl34,_cl34,rows34,_qNine,_qEighteen⟩ :=
    current.1.1.2 q30nine u31nine q32eighteen u33twelve
  obtain ⟨_uChoices,_au34,_p34,_match34,_v36,_l38,ul34,tl34,rl34,_ph34,_al35,_pl35⟩ :=
    current.1.1.1.2 q30nine u31nine q32eighteen u33twelve
  clear current _qSupport _qNine _qEighteen _future _returnZero
  have eighteenData : Q U L 34 = 18 →
      carry (R U L) 35 = 0 ∧
      (Q U L 35 = 9 → R U L 35 = 9 ∧ carry (R U L) (L - 36) = 1) ∧
      (U 35 = 9 → Q U L 35 = 9) ∧
      (Q U L 35 ≠ 9 → U 35 = 12 ∧
        EighteenReturnNextRows (T U L 35) (R U L 35) (Q U L 35)
          (carry U (L - 36)) (carry (T U L) (L - 36)) (carry (R U L) (L - 36))) := by
    intro q3418
    have selected := rows34
    rw [q3418] at selected
    obtain ⟨u346,t3414,r348,uh351,th350,rh351⟩ := selected_current_eighteen _ _ _ _ _ _ selected
    have unext : U 35 = 9 ∨ U 35 = 12 := by
      have small := ports
      unfold AncestorReturnPorts at small
      omega
    have ul35 : carry U 35 = 0 := by rw [row_low U 34,u346,ul34]
    have tl35 : carry (T U L) 35 = 1 := by rw [row_low (T U L) 34,t3414,tl34]
    have rl35 : carry (R U L) 35 = 0 := by rw [row_low (R U L) 34,r348,rl34]
    have ub := row_bit U L (L - 36) hU (Nat.sub_le _ _)
    have tb := row_bit (T U L) L (L - 36) hT (Nat.sub_le _ _)
    have rb := row_bit (R U L) L (L - 36) hR (Nat.sub_le _ _)
    have ucut : (U 35 + carry U (L - 36)) / 10 = 1 := by
      simpa only [uh351] using (row_high U L 35 hU (by omega)).symm
    have tcut : (T U L 35 + carry (T U L) (L - 36)) / 10 = 0 := by
      simpa only [th350] using (row_high (T U L) L 35 hT (by omega)).symm
    have rcut : (R U L 35 + carry (R U L) (L - 36)) / 10 = 1 := by
      simpa only [rh351] using (row_high (R U L) L 35 hR (by omega)).symm
    have et : T U L 35 = U 35 % 10 + (U 35 + carry U (L - 36)) % 10 := by
      simpa only [ul35,Nat.add_zero] using row_ng U L 35 hU (by omega) hcU
    have er : R U L 35 = (T U L 35 + 1) % 10 + (T U L 35 + carry (T U L) (L - 36)) % 10 := by
      simpa only [tl35] using row_ng (T U L) L 35 hT (by omega) hcT
    have eq : Q U L 35 = R U L 35 % 10 + (R U L 35 + carry (R U L) (L - 36)) % 10 := by
      simpa only [rl35,Nat.add_zero] using row_ng (R U L) L 35 hR (by omega) hcR
    exact ⟨rl35,eighteen_next_scalar _ _ _ _ _ _ _ unext ub tb rb ucut tcut rcut et er eq (nextEighteen q3418)⟩
  have qNot9 : Q U L 35 ≠ 9 := by
    intro q359
    rcases frame34.1 with q349 | q3418
    · have support := nextNine q349
      omega
    · obtain ⟨rl35,row9,_u9,_filtered⟩ := eighteenData q3418
      obtain ⟨r359,rh361⟩ := row9 q359
      have q3618 := eighteen_nine_with_high_B_forces_eighteen (Q U L) L 34
        hQ hB (by omega) hcQ q3418 q359 frame34.2.2.2.2.2.1
      have rl36 : carry (R U L) 36 = 0 := by rw [row_low (R U L) 35,r359,rl35]
      have rb37 := row_bit (R U L) L (L - 37) hR (Nat.sub_le _ _)
      have highR : (R U L 36 + carry (R U L) (L - 37)) / 10 = 1 := by
        simpa only [rh361] using (row_high (R U L) L 36 hR (by omega)).symm
      have he : Q U L 36 = R U L 36 % 10 + (R U L 36 + carry (R U L) (L - 37)) % 10 := by
        simpa only [rl36,Nat.add_zero] using row_ng (R U L) L 36 hR (by omega) hcR
      exact (high_one_zero_low_not_eighteen _ _ (hR.2.2.1 36 (by omega)) rb37 highR) (he.symm.trans q3618)
  have uNot9 : U 35 ≠ 9 := by
    intro u359
    have q3418 : Q U L 34 = 18 := by
      have small := ports
      unfold AncestorReturnPorts at small
      omega
    exact qNot9 ((eighteenData q3418).2.2.1 u359)
  refine ⟨qNot9,uNot9,?_⟩
  intro q3418
  obtain ⟨u3512,rows35⟩ := (eighteenData q3418).2.2.2 qNot9
  have p358 : P 35 = 8 := by
    have small := ports
    unfold AncestorReturnPorts at small
    omega
  have base5 : P 35 - A 34 = 5 := by
    have small := ports
    unfold AncestorReturnPorts at small
    omega
  have matched5 : Matched A V 35 5 := by simpa only [base5] using match35
  exact ⟨u3512,p358,matched5,rows35⟩

#print axioms eighteen_nine_with_high_B_forces_eighteen
#print axioms same_u26_nine_one_nine_zero_next_excludes_nine
end P196.Research.NormalSixteenZeroNextNineExclusion
