import NormalSixteenEighteenReturnSuccessor

namespace P196.Research.NormalSixteenEighteenFiveReturn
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
private theorem eighteen_return_low_carries (t r q a b c l m n : Nat)
    (hl : l ≤ 1) (hm : m ≤ 1) (hn : n ≤ 1)
    (h : EighteenReturnNextRows t r q a b c) :
    (12 + l) / 10 = 1 ∧ (t + m) / 10 = 0 ∧ (r + n) / 10 = 1 := by
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> omega

private theorem fourteen_row_scalar (b : Nat) (hb : b ≤ 1) :
    14 % 10 + (14 + b) % 10 = 8 + b := by
  rcases bit_cases b hb with rfl | rfl <;> decide

private theorem fourteen_high_cuts (b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1)
    (he : (8 + b + c) / 10 = 1) : b = 1 ∧ c = 1 := by
  omega

private theorem high_small_one_low_successor (y z a b : Nat)
    (hy : y ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (highY : (y + a) / 10 = 1) (highZ : (z + b) / 10 = 1)
    (he : z = (y + 1) % 10 + (y + a) % 10)
    (small : z % 10 + (z + b) % 10 ≤ 9) : 14 ≤ y ∧ y ≤ 16 := by
  have ylo : 9 ≤ y := by
    clear highZ he small
    omega
  have y10 : 10 ≤ y := by
    by_cases y9 : y = 9
    · have a1 : a = 1 := by
        clear highZ he small
        omega
      have z0 : z = 0 := by
        simpa only [y9,a1,Nat.reduceAdd,Nat.reduceMod] using he
      have bad : (z + b) / 10 = 0 := Nat.div_eq_of_lt (by omega)
      exact False.elim ((by decide : (0 : Nat) ≠ 1) (bad.symm.trans highZ))
    · omega
  have balance : z + 19 = 2 * y + a := by
    clear highZ small
    omega
  have zlo : 9 ≤ z := by
    clear highY he balance
    omega
  have zhi : z ≤ 14 := by
    clear hy ha highY he balance ylo y10
    by_cases z9 : z = 9
    · omega
    · have z10 : 10 ≤ z := by omega
      omega
  exact ⟨by omega,by omega⟩

private theorem five_growing_next_support (q y alpha beta : Nat)
    (hq : q ≤ 18) (ha : alpha ≤ 1) (hb : beta ≤ 1)
    (hcut : alpha = (q + beta) / 10)
    (he : y = q % 10 + 5 + alpha)
    (hy : 14 ≤ y ∧ y ≤ 16) : q = 9 ∨ q = 18 := by
  by_cases q9 : q = 9
  · exact Or.inl q9
  · by_cases qsmall : q ≤ 8
    · have alpha0 : alpha = 0 := by
        clear he hy
        omega
      have ysmall : y ≤ 13 := by
        clear hcut
        omega
      exact False.elim (by omega)
    · have qlarge : 10 ≤ q := by omega
      have alpha1 : alpha = 1 := by
        clear he hy
        omega
      exact Or.inr (by omega)

theorem five_with_fourteen_next_support (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i + 1 < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (qi : q i = 5) (ql : carry q i = 1)
    (bi : nextColumns q L i = 14)
    (bl : carry (nextColumns q L) i = 0)
    (cl : carry (nextColumns (nextColumns q L) (L + 1)) i = 0)
    (ch : carry (nextColumns (nextColumns q L) (L + 1)) ((L + 1) - i) = 1) :
    (q (i + 1) = 9 ∨ q (i + 1) = 18) ∧
    carry (nextColumns q L) (i + 1) = 1 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) (i + 1) = 0 ∧
    carry (nextColumns q L) ((L + 1) - (i + 1)) = 1 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) ((L + 1) - (i + 1)) = 1 := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  change B i = 14 at bi
  change carry B i = 0 at bl
  change carry C i = 0 at cl
  change carry C ((L + 1) - i) = 1 at ch
  have hC : Admissible (L + 1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L + 1) hB
  have hi0 : i < L + 1 := by omega
  have hi1 : i + 1 < L + 1 := Nat.lt.step hi
  have bb1 := row_bit B (L + 1) ((L + 1) - (i + 1)) hB (Nat.sub_le _ _)
  have cb1 := row_bit C (L + 1) ((L + 1) - (i + 1)) hC (Nat.sub_le _ _)
  have ci : C i = 8 + carry B ((L + 1) - (i + 1)) := by
    calc
      C i = (B i + carry B i) % 10 +
          (B i + carry B ((L + 1) - (i + 1))) % 10 := row_ng B (L + 1) i hB hi0 hB0
      _ = 8 + carry B ((L + 1) - (i + 1)) := by
        simpa only [bi,bl,Nat.add_zero] using fourteen_row_scalar _ bb1
  have cHigh : (8 + carry B ((L + 1) - (i + 1)) +
      carry C ((L + 1) - (i + 1))) / 10 = 1 := by
    simpa only [ch,ci] using (row_high C (L + 1) i hC hi0).symm
  obtain ⟨bh1,ch1⟩ := fourteen_high_cuts _ _ bb1 cb1 cHigh
  have ci9 : C i = 9 := by simpa only [bh1,Nat.reduceAdd] using ci
  have bl1 : carry B (i + 1) = 1 := by rw [row_low B i,bi,bl]
  have cl1 : carry C (i + 1) = 0 := by rw [row_low C i,ci9,cl]
  have bb2 := row_bit B (L + 1) ((L + 1) - (i + 2)) hB (Nat.sub_le _ _)
  have cb2 := row_bit C (L + 1) ((L + 1) - (i + 2)) hC (Nat.sub_le _ _)
  have highB : (B (i + 1) + carry B ((L + 1) - (i + 2))) / 10 = 1 := by
    simpa only [Nat.add_assoc,bh1] using (row_high B (L + 1) (i + 1) hB hi1).symm
  have highC : (C (i + 1) + carry C ((L + 1) - (i + 2))) / 10 = 1 := by
    simpa only [Nat.add_assoc,ch1] using (row_high C (L + 1) (i + 1) hC hi1).symm
  have ce : C (i + 1) = (B (i + 1) + 1) % 10 +
      (B (i + 1) + carry B ((L + 1) - (i + 2))) % 10 := by
    simpa only [Nat.add_assoc,bl1] using row_ng B (L + 1) (i + 1) hB hi1 hB0
  have de : C (i + 1) % 10 +
      (C (i + 1) + carry C ((L + 1) - (i + 2))) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) (i + 1) hC hi1 hC0
    simp only [Nat.add_assoc,cl1,Nat.add_zero] at he
    rw [← he]
    exact hsmall (i + 1) hi1
  have profile := high_small_one_low_successor _ _ _ _ (hB.2.2.1 (i + 1) hi1) bb2 cb2 highB highC ce de
  have qb1 := row_bit q L (L - (i + 1)) hq (Nat.sub_le _ _)
  have qb2 := row_bit q L (L - (i + 2)) hq (Nat.sub_le _ _)
  have qcut : carry q (L - (i + 1)) = (q (i + 1) + carry q (L - (i + 2))) / 10 := by
    simpa only [Nat.add_assoc] using row_high q L (i + 1) hq hi
  have ql1 : carry q (i + 1) = 0 := by rw [row_low q i,qi,ql]
  have smallMod : (5 + carry q (L - (i + 1))) % 10 = 5 + carry q (L - (i + 1)) :=
    Nat.mod_eq_of_lt (by omega)
  have bn : B (i + 1) = q (i + 1) % 10 + 5 + carry q (L - (i + 1)) := by
    simpa only [qi,ql1,Nat.add_zero,smallMod,Nat.add_assoc] using row_grow q L i hq hi hg
  have support := five_growing_next_support _ _ _ _ (hq.2.2.1 (i + 1) hi) qb1 qb2 qcut bn profile
  exact ⟨support,bl1,cl1,bh1,ch1⟩

private theorem five_return_triple_scalar (u t r q a b c : Nat)
    (hu : 14 ≤ u) (hUmax : u ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : (u + a) / 10 = 1) (hT : (t + b) / 10 = 1) (hR : (r + c) / 10 = 1)
    (et : t = (u + 1) % 10 + (u + a) % 10)
    (er : r = t % 10 + (t + b) % 10)
    (eq : q = (r + 1) % 10 + (r + c) % 10)
    (hq : q = 9 ∨ q = 18) :
    u = 18 ∧ t = 17 ∧ r = 14 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have choices : u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by
    clear ha hb hc hU hT hR et er eq hq
    omega
  rcases choices with rfl | rfl | rfl | rfl | rfl <;>
    rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases b hb with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at eq <;> subst q <;>
    simp at hU hT hR hq ⊢

private theorem eighteen_from_eight_predecessor (p n : Nat)
    (hlo : 4 ≤ p) (hhi : p ≤ 15) (hn : n ≤ 1)
    (he : 18 = p % 10 + 8 + (p + n) / 10) :
    p = 9 ∧ (p + n) / 10 = 1 ∧ n = 1 := by
  have hdiv : (p + n) / 10 ≤ 1 := by
    clear he
    omega
  have remainder9 : p % 10 = 9 := by omega
  have p9 : p = 9 := by
    clear he hdiv hn
    omega
  have cut1 : (p + n) / 10 = 1 := by omega
  have n1 : n = 1 := by omega
  exact ⟨p9,cut1,n1⟩

private theorem nine_transfer_matched (a low alpha beta delta : Nat)
    (h : CarryTransfer 5 a low alpha beta delta 9) :
    a = 4 + 9 * beta ∧ low = beta := by
  rcases h with normal | lower | upper
  · exact ⟨by have balance := normal.1; omega,normal.2⟩
  · have impossible := lower.2.2.2.2.2
    omega
  · have impossible := upper.2.2.2.2.2
    omega

theorem same_u26_nine_one_nine_eighteen_five_return
    (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    (((((((((((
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
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 36) := by
  have current := same_u26_nine_one_nine_eighteen_return_successor
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU
    hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25
    hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen u33twelve q3418 q355
  obtain ⟨plo,phi,_ulo,uhi,_zero,five⟩ := current.2 q30nine u31nine q32eighteen u33twelve q3418
  have ulo := five q355
  obtain ⟨_qNot9,_uNot9,eighteen⟩ := current.1.2 q30nine u31nine q32eighteen u33twelve
  obtain ⟨u3512,p358,match35,rows35⟩ := eighteen q3418
  obtain ⟨_ports,_match35,v37,l39,pl36,_ph35,_future⟩ :=
    current.1.1.2 q30nine u31nine q32eighteen u33twelve
  obtain ⟨_q34choices,ql340,b349,c349,bh351,ch351,bl340,cl340,_rows34,_nine34,_eighteen34⟩ :=
    current.1.1.1.1.2 q30nine u31nine q32eighteen u33twelve
  clear current five eighteen _zero _ports _match35 _future _rows34 _nine34 _eighteen34
  let B := nextColumns (Q U L) L
  let C := nextColumns B (L + 1)
  change B 34 = 9 at b349
  change C 34 = 9 at c349
  change carry B 34 = 0 at bl340
  change carry C 34 = 0 at cl340
  change carry B ((L + 1) - 35) = 1 at bh351
  change carry C ((L + 1) - 35) = 1 at ch351
  have bl350 : carry B 35 = 0 := by rw [row_low B 34,b349,bl340]
  have cl350 : carry C 35 = 0 := by rw [row_low C 34,c349,cl340]
  have ql351 : carry (Q U L) 35 = 1 := by rw [row_low (Q U L) 34,q3418,ql340]
  have ql360 : carry (Q U L) 36 = 0 := by rw [row_low (Q U L) 35,q355,ql351]
  have qb36 := row_bit (Q U L) L (L - 36) hQ (Nat.sub_le _ _)
  have qh350 : carry (Q U L) (L - 35) = 0 := by
    have he : carry (Q U L) (L - 35) = (Q U L 35 + carry (Q U L) (L - 36)) / 10 :=
      row_high (Q U L) L 35 hQ (by omega)
    rw [q355] at he
    exact he.trans (Nat.div_eq_of_lt (by omega))
  have b3514 : B 35 = 14 := by
    have he := row_grow (Q U L) L 34 hQ (by omega) hcQ
    simpa only [q355,ql351,q3418,qh350,Nat.reduceAdd,Nat.reduceMod] using he
  have future := five_with_fourteen_next_support (Q U L) L 35 hQ hB
    (by omega) hcQ hcB hcC hsmall q355 ql351 b3514 bl350 cl350 ch351
  obtain ⟨qSupport,bl361,cl360,bh361,ch361⟩ := future
  have selected35 : T U L 35 = 5 ∧ R U L 35 = 12 ∧
      carry U (L - 36) = 1 ∧ carry (T U L) (L - 36) = 1 ∧
      carry (R U L) (L - 36) = 1 := by
    rcases rows35 with row0 | row5
    · exact False.elim ((by decide : (0 : Nat) ≠ 5) (row0.2.2.1.symm.trans q355))
    · exact ⟨row5.1,row5.2.1,row5.2.2.2.1,row5.2.2.2.2.1,row5.2.2.2.2.2⟩
  obtain ⟨t355,r3512,uh361,th361,rh361⟩ := selected35
  have lowQuotients := eighteen_return_low_carries _ _ _ _ _ _ _ _ _
    (row_bit U L 35 hU (by omega)) (row_bit (T U L) L 35 hT (by omega))
    (row_bit (R U L) L 35 hR (by omega)) rows35
  have ul361 : carry U 36 = 1 := by
    calc
      carry U 36 = (U 35 + carry U 35) / 10 := row_low U 35
      _ = 1 := by simpa only [u3512] using lowQuotients.1
  have tl360 : carry (T U L) 36 = 0 := (row_low (T U L) 35).trans lowQuotients.2.1
  have rl361 : carry (R U L) 36 = 1 := (row_low (R U L) 35).trans lowQuotients.2.2
  have ub37 := row_bit U L (L - 37) hU (Nat.sub_le _ _)
  have tb37 := row_bit (T U L) L (L - 37) hT (Nat.sub_le _ _)
  have rb37 := row_bit (R U L) L (L - 37) hR (Nat.sub_le _ _)
  have highU : (U 36 + carry U (L - 37)) / 10 = 1 := by
    simpa only [uh361] using (row_high U L 36 hU (by omega)).symm
  have highT : (T U L 36 + carry (T U L) (L - 37)) / 10 = 1 := by
    simpa only [th361] using (row_high (T U L) L 36 hT (by omega)).symm
  have highR : (R U L 36 + carry (R U L) (L - 37)) / 10 = 1 := by
    simpa only [rh361] using (row_high (R U L) L 36 hR (by omega)).symm
  have et : T U L 36 = (U 36 + 1) % 10 + (U 36 + carry U (L - 37)) % 10 := by
    simpa only [ul361] using row_ng U L 36 hU (by omega) hcU
  have er : R U L 36 = T U L 36 % 10 + (T U L 36 + carry (T U L) (L - 37)) % 10 := by
    simpa only [tl360,Nat.add_zero] using row_ng (T U L) L 36 hT (by omega) hcT
  have eq : Q U L 36 = (R U L 36 + 1) % 10 + (R U L 36 + carry (R U L) (L - 37)) % 10 := by
    simpa only [rl361] using row_ng (R U L) L 36 hR (by omega) hcR
  obtain ⟨u3618,t3617,r3614,q369,uh370,th370,rh370⟩ :=
    five_return_triple_scalar _ _ _ _ _ _ _ ulo uhi ub37 tb37 rb37 highU highT highR et er eq qSupport
  have pn37 := row_bit P W (W - 37) hP (Nat.sub_le _ _)
  have pb36 := row_bit P W (W - 36) hP (Nat.sub_le _ _)
  have ph36 : carry P (W - 36) = (P 36 + carry P (W - 37)) / 10 :=
    row_high P W 36 hP (by omega)
  have pMod : (8 + carry P (W - 36)) % 10 = 8 + carry P (W - 36) :=
    Nat.mod_eq_of_lt (by omega)
  have emitP : 18 = P 36 % 10 + 8 + (P 36 + carry P (W - 37)) / 10 := by
    have he := row_grow P W 35 hP (by omega) hGrowP
    rw [hPU 36 (by omega),u3618,pl36,p358,Nat.add_zero,pMod,ph36] at he
    simpa only [Nat.add_assoc] using he
  obtain ⟨p369,pdiv1,ph371⟩ := eighteen_from_eight_predecessor _ _ plo phi pn37 emitP
  have ph361 : carry P (W - 36) = 1 := ph36.trans pdiv1
  have transfer := same_matched_ancestor_transfer A P V 35 5 hA (by omega) hGrowA hAP (by decide) match35
  have fixed : CarryTransfer 5 (A 36) (carry A 37) (carry A (V - 35))
      (carry A (V - 36)) (carry A (V - 37)) 9 := by
    simpa only [p369] using transfer
  have matched36 : Matched A V 36 4 := nine_transfer_matched _ _ _ _ _ fixed
  have room := matched_terminal_room A V 36 4 (by omega) (Nat.le_of_eq hA0) hGrowA matched36
  have pl370 : carry P 37 = 0 := by rw [row_low P 36,p369,pl36]
  have ul371 : carry U 37 = 1 := by rw [row_low U 36,u3618,ul361]
  have tl371 : carry (T U L) 37 = 1 := by rw [row_low (T U L) 36,t3617,tl360]
  have rl371 : carry (R U L) 37 = 1 := by rw [row_low (R U L) 36,r3614,rl361]
  have ql370 : carry (Q U L) 37 = 0 := by rw [row_low (Q U L) 36,q369,ql360]
  have qMod : (5 + carry (Q U L) (L - 36)) % 10 = 5 + carry (Q U L) (L - 36) :=
    Nat.mod_eq_of_lt (by omega)
  have b36 : B 36 = 14 + carry (Q U L) (L - 36) := by
    have he := row_grow (Q U L) L 35 hQ (by omega) hcQ
    simpa only [q369,q355,ql360,Nat.add_zero,Nat.reduceMod,qMod,← Nat.add_assoc,Nat.reduceAdd] using he
  have notStandard : ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 36 := by
    intro old
    have nine : B 36 = 9 := old.2.2.2.1
    have lower : 14 ≤ B 36 := by rw [b36]; omega
    exact (by decide : ¬ ((14 : Nat) ≤ 9)) (nine ▸ lower)
  exact ⟨u3618,t3617,r3614,q369,p369,matched36,by omega,by omega,
    pl370,ph361,ph371,ul371,tl371,rl371,uh370,th370,rh370,ql360,ql370,
    b36,bl361,cl360,bh361,ch361,notStandard⟩

#print axioms five_with_fourteen_next_support
#print axioms same_u26_nine_one_nine_eighteen_five_return
end P196.Research.NormalSixteenEighteenFiveReturn
