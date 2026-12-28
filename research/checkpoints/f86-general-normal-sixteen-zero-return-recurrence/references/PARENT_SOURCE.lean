import NormalSixteenTwelveMatchedReturn

namespace P196.Research.NormalSixteenZeroFutureReturn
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

private theorem twelve_zero_row (t r q a b c : Nat)
    (rows : EighteenFutureRows 12 t r q a b c) (notFive : q ≠ 5) :
    t = 4 ∧ r = 10 ∧ q = 0 ∧ a = 0 ∧ b = 1 ∧ c = 0 := by
  unfold EighteenFutureRows at rows
  omega

private theorem bit_cases (b : Nat) (hb : b≤1) : b=0 ∨ b=1 := by omega
private theorem small_double_high (y z a b : Nat)
    (hy : y ≤ 10) (ha : a ≤ 1) (hb : b ≤ 1)
    (highY : (y + a) / 10 = 1) (highZ : (z + b) / 10 = 1)
    (he : z = y % 10 + (y + a) % 10) :
    y = 9 ∧ a = 1 ∧ z = 9 ∧ b = 1 := by
  have lo : 9 ≤ y := by
    clear highZ he
    omega
  have choices : y = 9 ∨ y = 10 := by omega
  rcases choices with rfl | rfl
  · have a1 : a = 1 := by
      clear highZ he
      omega
    rw [a1] at he
    have z9 : z = 9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using he
    rw [z9] at highZ
    exact ⟨rfl,a1,z9,by omega⟩
  · have ze : z = a := by
      have rem : (10 + a) % 10 = a := by omega
      simpa only [Nat.reduceMod,rem,Nat.zero_add] using he
    rw [ze] at highZ
    omega

private theorem zero_growing_support (q y alpha beta : Nat)
    (hq : q ≤ 18) (ha : alpha ≤ 1) (hb : beta ≤ 1)
    (hcut : alpha = (q + beta) / 10)
    (he : y = q % 10 + alpha) (hy : y = 9) :
    (q = 9 ∧ alpha = 0 ∧ beta = 0) ∨ (q = 18 ∧ alpha = 1) := by
  by_cases small : q ≤ 9
  · rw [Nat.mod_eq_of_lt (by omega : q < 10)] at he
    have a0 : alpha = 0 := by omega
    exact Or.inl ⟨by omega,a0,by omega⟩
  · have a1 : alpha = 1 := by
      clear he hy
      omega
    have qdiv : q / 10 = 1 := by omega
    have balance := Nat.mod_add_div q 10
    rw [qdiv] at balance
    exact Or.inr ⟨by omega,a1⟩

theorem future_zero_with_nine_double_high (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i + 1 < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hzero : q i = 0) (hBi : nextColumns q L i = 9)
    (hBh : carry (nextColumns q L) ((L + 1) - i) = 1)
    (hCh : carry (nextColumns (nextColumns q L) (L + 1)) ((L + 1) - i) = 1)
    (hBl : carry (nextColumns q L) i = 0)
    (hCl : carry (nextColumns (nextColumns q L) (L + 1)) i = 0) :
    ((q (i + 1) = 9 ∧ carry q (L - (i + 1)) = 0 ∧
        carry q (L - (i + 2)) = 0) ∨
     (q (i + 1) = 18 ∧ carry q (L - (i + 1)) = 1)) ∧
    nextColumns q L (i + 1) = 9 ∧
    nextColumns (nextColumns q L) (L + 1) (i + 1) = 9 ∧
    carry (nextColumns q L) (i + 1) = 0 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) (i + 1) = 0 ∧
    carry (nextColumns q L) ((L + 1) - (i + 1)) = 1 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) ((L + 1) - (i + 1)) = 1 ∧
    carry (nextColumns q L) ((L + 1) - (i + 2)) = 1 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) ((L + 1) - (i + 2)) = 1 ∧
    carry q (i + 1) = 0 := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change B i = 9 at hBi
  change carry B ((L + 1) - i) = 1 at hBh
  change carry C ((L + 1) - i) = 1 at hCh
  change carry B i = 0 at hBl
  change carry C i = 0 at hCl
  have hC : Admissible (L + 1) C := by
    simpa only [C,nextWidth,hB0,if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have hi0 : i < L := by omega
  have hiB : i < L + 1 := Nat.lt.step hi0
  have hinB : i + 1 < L + 1 := Nat.lt.step hi
  have bb1 := row_bit B (L + 1) ((L + 1) - (i + 1)) hB (Nat.sub_le _ _)
  have bh1 : carry B ((L + 1) - (i + 1)) = 1 := by
    have he := row_high B (L + 1) i hB hiB
    rw [hBh,hBi] at he
    omega
  have ci : C i = 9 := by
    simpa only [hBi,hBl,bh1,Nat.reduceAdd,Nat.reduceMod] using row_ng B (L + 1) i hB hiB hB0
  have cb1 := row_bit C (L + 1) ((L + 1) - (i + 1)) hC (Nat.sub_le _ _)
  have ch1 : carry C ((L + 1) - (i + 1)) = 1 := by
    have he := row_high C (L + 1) i hC hiB
    rw [hCh,ci] at he
    omega
  have bl1 : carry B (i + 1) = 0 := by rw [row_low B i,hBi,hBl]
  have cl1 : carry C (i + 1) = 0 := by rw [row_low C i,ci,hCl]
  have ql1 : carry q (i + 1) = 0 := by
    have bit := row_bit q L i hq (Nat.le_of_lt hi0)
    rw [row_low q i,hzero,Nat.zero_add]
    exact Nat.div_eq_of_lt (by omega)
  have qb1 := row_bit q L (L - (i + 1)) hq (Nat.sub_le _ _)
  have b1 : B (i + 1) = q (i + 1) % 10 + carry q (L - (i + 1)) := by
    have he := row_grow q L i hq hi hg
    have rem : carry q (L - (i + 1)) % 10 = carry q (L - (i + 1)) := Nat.mod_eq_of_lt (by omega)
    simpa only [ql1,hzero,Nat.add_zero,Nat.zero_add,rem] using he
  have yBound : B (i + 1) ≤ 10 := by
    have rem := Nat.mod_lt (q (i + 1)) (by decide : 0 < 10)
    omega
  have bb2 := row_bit B (L + 1) ((L + 1) - (i + 2)) hB (Nat.sub_le _ _)
  have cb2 := row_bit C (L + 1) ((L + 1) - (i + 2)) hC (Nat.sub_le _ _)
  have highB : (B (i + 1) + carry B ((L + 1) - (i + 2))) / 10 = 1 := by
    simpa only [Nat.add_assoc,bh1] using (row_high B (L + 1) (i + 1) hB hinB).symm
  have highC : (C (i + 1) + carry C ((L + 1) - (i + 2))) / 10 = 1 := by
    simpa only [Nat.add_assoc,ch1] using (row_high C (L + 1) (i + 1) hC hinB).symm
  have ce : C (i + 1) = B (i + 1) % 10 +
      (B (i + 1) + carry B ((L + 1) - (i + 2))) % 10 := by
    simpa only [Nat.add_assoc,bl1,Nat.add_zero] using row_ng B (L + 1) (i + 1) hB hinB hB0
  obtain ⟨bNine,bh2,cNine,ch2⟩ := small_double_high _ _ _ _ yBound bb2 cb2 highB highC ce
  have qb2 := row_bit q L (L - (i + 2)) hq (Nat.sub_le _ _)
  have qcut : carry q (L - (i + 1)) = (q (i + 1) + carry q (L - (i + 2))) / 10 := by
    simpa only [Nat.add_assoc] using row_high q L (i + 1) hq hi
  have support := zero_growing_support _ _ _ _ (hq.2.2.1 (i + 1) hi) qb1 qb2 qcut b1 bNine
  exact ⟨support,bNine,cNine,bl1,cl1,bh1,ch1,bh2,ch2,ql1⟩

def ZeroFutureReturnRows (u t r q a b c : Nat) : Prop :=
    (u = 4 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
    (u = 5 ∧ t = 12 ∧ r = 4 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
    (u = 6 ∧ t = 14 ∧ r = 8 ∧ q = 18 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
    (u = 6 ∧ t = 14 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
    (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 0)

private theorem zero_return_rows (u t r q a b c : Nat)
    (hu : u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 9)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (highU : (u + a) / 10 = 0) (highT : (t + b) / 10 = 1)
    (highR : (r + c) / 10 = 0)
    (et : t = (u + 1) % 10 + (u + a) % 10)
    (er : r = t % 10 + (t + b) % 10)
    (eq : q = (r + 1) % 10 + (r + c) % 10)
    (hq : q = 9 ∨ q = 18) : ZeroFutureReturnRows u t r q a b c := by
  rcases hu with rfl | rfl | rfl | rfl <;>
    rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases b hb with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at eq <;> subst q <;>
    simp [ZeroFutureReturnRows] at highU highT highR hq ⊢

theorem same_u26_nine_one_nine_zero_future_return
    (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    ((((((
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
      (Q U L 34 = 18 → carry (Q U L) (L - 34) = 1)) := by
  have current := same_u26_nine_one_nine_twelve_returns_matched
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU
    hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25
    hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen u33twelve
  obtain ⟨uChoices,_au,_pa,_matched,_v36,l38,ul341,tl340,rl341,_ph341,_al350,_pl351⟩ :=
    current.2 q30nine u31nine q32eighteen u33twelve
  obtain ⟨noFive,_v35,_l37,twelve⟩ := current.1.2 q30nine u31nine q32eighteen
  obtain ⟨q330,_p332,_pl340,_eu,_ubound⟩ := twelve u33twelve
  obtain ⟨bh33,ch33,bl33,cl33,_support,rows33⟩ := current.1.1.2 q30nine u31nine q32eighteen
  clear current twelve _support
  have selected : EighteenFutureRows 12 (T U L 33) (R U L 33) (Q U L 33)
      (carry U (L - 34)) (carry (T U L) (L - 34)) (carry (R U L) (L - 34)) := by
    simpa only [u33twelve] using rows33
  obtain ⟨_t334,_r3310,_qzero,uh340,th341,rh340⟩ := twelve_zero_row _ _ _ _ _ _ selected noFive
  clear rows33 selected noFive
  have ql331 : carry (Q U L) 33 = 1 := by
    have bit := row_bit (Q U L) L 32 hQ (by omega)
    have he : carry (Q U L) 33 = (Q U L 32 + carry (Q U L) 32) / 10 := row_low (Q U L) 32
    rw [q32eighteen] at he
    omega
  have qh330 : carry (Q U L) (L - 33) = 0 := by
    have bit := row_bit (Q U L) L (L - 34) hQ (Nat.sub_le _ _)
    have he : carry (Q U L) (L - 33) = (Q U L 33 + carry (Q U L) (L - 34)) / 10 := row_high (Q U L) L 33 hQ (by omega)
    rw [q330,Nat.zero_add] at he
    exact he.trans (Nat.div_eq_of_lt (by omega))
  have b339 : nextColumns (Q U L) L 33 = 9 := by
    have he : nextColumns (Q U L) L 33 = (Q U L 33 + carry (Q U L) 33) % 10 +
        (Q U L 32 + carry (Q U L) (L - 33)) % 10 := row_grow (Q U L) L 32 hQ (by omega) hcQ
    simpa only [q330,ql331,q32eighteen,qh330,Nat.reduceAdd,Nat.reduceMod] using he
  have future := future_zero_with_nine_double_high (Q U L) L 33 hQ hB (by omega) hcQ hcB
    q330 b339 bh33 ch33 bl33 cl33
  change ((Q U L 34 = 9 ∧ carry (Q U L) (L - 34) = 0 ∧ carry (Q U L) (L - 35) = 0) ∨
    (Q U L 34 = 18 ∧ carry (Q U L) (L - 34) = 1)) ∧
    nextColumns (Q U L) L 34 = 9 ∧
    nextColumns (nextColumns (Q U L) L) (L + 1) 34 = 9 ∧
    carry (nextColumns (Q U L) L) 34 = 0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 34 = 0 ∧
    carry (nextColumns (Q U L) L) ((L + 1) - 34) = 1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 34) = 1 ∧
    carry (nextColumns (Q U L) L) ((L + 1) - 35) = 1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 35) = 1 ∧
    carry (Q U L) 34 = 0 at future
  obtain ⟨qports,b349,c349,bl340,cl340,_bh341,_ch341,bh351,ch351,ql340⟩ := future
  have qSupport : Q U L 34 = 9 ∨ Q U L 34 = 18 := by
    rcases qports with nine | eighteen
    · exact Or.inl nine.1
    · exact Or.inr eighteen.1
  have ub35 := row_bit U L (L - 35) hU (Nat.sub_le _ _)
  have tb35 := row_bit (T U L) L (L - 35) hT (Nat.sub_le _ _)
  have rb35 := row_bit (R U L) L (L - 35) hR (Nat.sub_le _ _)
  have highU : (U 34 + carry U (L - 35)) / 10 = 0 := by
    have he : carry U (L - 34) = (U 34 + carry U (L - 35)) / 10 := row_high U L 34 hU (by omega)
    exact he.symm.trans uh340
  have highT : (T U L 34 + carry (T U L) (L - 35)) / 10 = 1 := by
    have he : carry (T U L) (L - 34) = (T U L 34 + carry (T U L) (L - 35)) / 10 := row_high (T U L) L 34 hT (by omega)
    exact he.symm.trans th341
  have highR : (R U L 34 + carry (R U L) (L - 35)) / 10 = 0 := by
    have he : carry (R U L) (L - 34) = (R U L 34 + carry (R U L) (L - 35)) / 10 := row_high (R U L) L 34 hR (by omega)
    exact he.symm.trans rh340
  have et : T U L 34 = (U 34 + 1) % 10 + (U 34 + carry U (L - 35)) % 10 := by
    have he : T U L 34 = (U 34 + carry U 34) % 10 + (U 34 + carry U (L - 35)) % 10 := row_ng U L 34 hU (by omega) hcU
    simpa only [ul341] using he
  have er : R U L 34 = T U L 34 % 10 + (T U L 34 + carry (T U L) (L - 35)) % 10 := by
    have he : R U L 34 = (T U L 34 + carry (T U L) 34) % 10 + (T U L 34 + carry (T U L) (L - 35)) % 10 := row_ng (T U L) L 34 hT (by omega) hcT
    simpa only [tl340,Nat.add_zero] using he
  have eq : Q U L 34 = (R U L 34 + 1) % 10 + (R U L 34 + carry (R U L) (L - 35)) % 10 := by
    have he : Q U L 34 = (R U L 34 + carry (R U L) 34) % 10 + (R U L 34 + carry (R U L) (L - 35)) % 10 := row_ng (R U L) L 34 hR (by omega) hcR
    simpa only [rl341] using he
  have rows := zero_return_rows _ _ _ _ _ _ _ uChoices ub35 tb35 rb35 highU highT highR et er eq qSupport
  refine ⟨qSupport,ql340,b349,c349,bh351,ch351,bl340,cl340,rows,?_,?_⟩
  · intro q9
    rcases qports with nine | eighteen
    · exact nine.2
    · exact False.elim ((by decide : (9 : Nat) ≠ 18) (q9.symm.trans eighteen.1))
  · intro q18
    rcases qports with nine | eighteen
    · exact False.elim ((by decide : (18 : Nat) ≠ 9) (q18.symm.trans nine.1))
    · exact eighteen.2

#print axioms future_zero_with_nine_double_high
#print axioms same_u26_nine_one_nine_zero_future_return
end P196.Research.NormalSixteenZeroFutureReturn
