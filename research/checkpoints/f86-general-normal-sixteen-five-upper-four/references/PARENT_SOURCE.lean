import NormalSixteenEighteenFiveReturn

namespace P196.Research.NormalSixteenFiveNextPorts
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
def NineFiveNextSupport (q : Nat) : Prop :=
  q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨
  q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 14 ∨ q = 15 ∨ q = 16

def FiveNextRows (u t r q a b c : Nat) : Prop :=
  (u = 0 ∧ t = 1 ∧ r = 3 ∧ q = 7 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
  (u = 0 ∧ t = 1 ∧ r = 4 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
  (u = 0 ∧ t = 1 ∧ r = 4 ∧ q = 10 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
  (u = 0 ∧ t = 2 ∧ r = 5 ∧ q = 11 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (u = 0 ∧ t = 2 ∧ r = 6 ∧ q = 14 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
  (u = 1 ∧ t = 3 ∧ r = 7 ∧ q = 15 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
  (u = 1 ∧ t = 3 ∧ r = 7 ∧ q = 16 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
  (u = 1 ∧ t = 4 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
  (u = 4 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
  (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 0)

private theorem bounded_eighteen_cases (q : Nat) (hq : q ≤ 18) :
    q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨
    q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨
    q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 := by omega

private theorem nine_cut_scalar (a : Nat) (ha : a ≤ 1) :
    (9 + a) / 10 = a := by
  rcases bit_cases a ha with rfl | rfl <;> decide

private theorem fourteen_carry_scalar (a : Nat) (ha : a ≤ 1) :
    (14 + a + 1) / 10 = 1 := by
  rcases bit_cases a ha with rfl | rfl <;> decide

private theorem nine_five_future_scalar (q beta e f alpha y b z w c : Nat)
    (hq : q ≤ 18) (hb : beta ≤ 1) (he : e ≤ 1) (hf : f ≤ 1)
    (ea : alpha = (q + beta) / 10)
    (ey : y = q % 10 + (9 + alpha) % 10)
    (eb : b = (y + e) / 10)
    (ez : z = (14 + alpha + 1) % 10 + (14 + alpha + b) % 10)
    (ew : w = (y + 1) % 10 + (y + e) % 10)
    (ec : c = (w + f) / 10)
    (high : (z + c) / 10 = 1)
    (small0 : z % 10 + (z + c) % 10 ≤ 9)
    (small1 : (w + z / 10) % 10 + (w + f) % 10 ≤ 9) :
    NineFiveNextSupport q ∧ (q = 9 → alpha = 1 ∧ z / 10 = 1 ∧ y = 9) := by
  subst alpha
  subst y
  subst b
  subst z
  subst w
  subst c
  rcases bounded_eighteen_cases q hq with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit_cases beta hb with rfl | rfl <;>
    rcases bit_cases e he with rfl | rfl <;>
    rcases bit_cases f hf with rfl | rfl <;>
    simp [NineFiveNextSupport] at high small0 small1 ⊢

theorem nine_after_five_next_support (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i + 1 < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (qi : q i = 9) (ql : carry q i = 0)
    (bi : nextColumns q L i = 14 + carry q (L - i))
    (bl : carry (nextColumns q L) i = 1)
    (cl : carry (nextColumns (nextColumns q L) (L + 1)) i = 0)
    (ch : carry (nextColumns (nextColumns q L) (L + 1)) ((L + 1) - i) = 1) :
    NineFiveNextSupport (q (i + 1)) ∧
    carry (nextColumns q L) (i + 1) = 1 ∧
    (q (i + 1) = 9 → carry q (L - (i + 1)) = 1 ∧
      nextColumns q L (i + 1) = 9 ∧
      carry (nextColumns (nextColumns q L) (L + 1)) (i + 1) = 1) := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  change B i = 14 + carry q (L - i) at bi
  change carry B i = 1 at bl
  change carry C i = 0 at cl
  change carry C ((L + 1) - i) = 1 at ch
  have hC : Admissible (L + 1) C := by
    simpa only [C,nextWidth,hB0,if_true] using NormalizationBridge.admissible_next B (L + 1) hB
  have hi0 : i < L + 1 := by omega
  have hi1 : i + 1 < L + 1 := Nat.lt.step hi
  have qb0 := row_bit q L (L - i) hq (Nat.sub_le _ _)
  have qb1 := row_bit q L (L - (i + 1)) hq (Nat.sub_le _ _)
  have qb2 := row_bit q L (L - (i + 2)) hq (Nat.sub_le _ _)
  have eb2 := row_bit B (L + 1) ((L + 1) - (i + 2)) hB (Nat.sub_le _ _)
  have fb2 := row_bit C (L + 1) ((L + 1) - (i + 2)) hC (Nat.sub_le _ _)
  have qh : carry q (L - i) = carry q (L - (i + 1)) := by
    calc
      carry q (L - i) = (q i + carry q (L - (i + 1))) / 10 :=
        row_high q L i hq (by omega)
      _ = carry q (L - (i + 1)) := by
        simpa only [qi] using nine_cut_scalar _ qb1
  have ea : carry q (L - (i + 1)) = (q (i + 1) + carry q (L - (i + 2))) / 10 := by
    simpa only [Nat.add_assoc] using row_high q L (i + 1) hq hi
  have ql1 : carry q (i + 1) = 0 := by rw [row_low q i,qi,ql]
  have ey : B (i + 1) = q (i + 1) % 10 + (9 + carry q (L - (i + 1))) % 10 := by
    simpa only [qi,ql1,Nat.add_zero] using row_grow q L i hq hi hg
  have eb : carry B ((L + 1) - (i + 1)) =
      (B (i + 1) + carry B ((L + 1) - (i + 2))) / 10 := by
    simpa only [Nat.add_assoc] using row_high B (L + 1) (i + 1) hB hi1
  have ez : C i = (14 + carry q (L - (i + 1)) + 1) % 10 +
      (14 + carry q (L - (i + 1)) + carry B ((L + 1) - (i + 1))) % 10 := by
    simpa only [bi,bl,qh] using row_ng B (L + 1) i hB hi0 hB0
  have bl1 : carry B (i + 1) = 1 := by
    calc
      carry B (i + 1) = (B i + carry B i) / 10 := row_low B i
      _ = 1 := by simpa only [bi,bl] using fourteen_carry_scalar _ qb0
  have cl1 : carry C (i + 1) = C i / 10 := by rw [row_low C i,cl,Nat.add_zero]
  have ew : C (i + 1) = (B (i + 1) + 1) % 10 +
      (B (i + 1) + carry B ((L + 1) - (i + 2))) % 10 := by
    simpa only [Nat.add_assoc,bl1] using row_ng B (L + 1) (i + 1) hB hi1 hB0
  have ec : carry C ((L + 1) - (i + 1)) =
      (C (i + 1) + carry C ((L + 1) - (i + 2))) / 10 := by
    simpa only [Nat.add_assoc] using row_high C (L + 1) (i + 1) hC hi1
  have high : (C i + carry C ((L + 1) - (i + 1))) / 10 = 1 := by
    simpa only [ch] using (row_high C (L + 1) i hC hi0).symm
  have small0 : C i % 10 + (C i + carry C ((L + 1) - (i + 1))) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) i hC hi0 hC0
    simp only [cl,Nat.add_zero] at he
    rw [← he]
    exact hsmall i hi0
  have small1 : (C (i + 1) + C i / 10) % 10 +
      (C (i + 1) + carry C ((L + 1) - (i + 2))) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) (i + 1) hC hi1 hC0
    simp only [Nat.add_assoc,cl1] at he
    rw [← he]
    exact hsmall (i + 1) hi1
  have scalar := nine_five_future_scalar _ _ _ _ _ _ _ _ _ _
    (hq.2.2.1 (i + 1) hi) qb2 eb2 fb2 ea ey eb ez ew ec high small0 small1
  refine ⟨scalar.1,bl1,?_⟩
  intro qnine
  obtain ⟨qh1,clnext,bnext⟩ := scalar.2 qnine
  exact ⟨qh1,bnext,cl1.trans clnext⟩

private theorem five_next_triple_scalar (u t r q a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : (u + a) / 10 = 0) (hT : (t + b) / 10 = 0) (hR : (r + c) / 10 = 0)
    (et : t = (u + 1) % 10 + (u + a) % 10)
    (er : r = (t + 1) % 10 + (t + b) % 10)
    (eq : q = (r + 1) % 10 + (r + c) % 10)
    (support : NineFiveNextSupport q) :
    FiveNextRows u t r q a b c ∧ (u = 0 ∨ u = 1 ∨ u = 4 ∨ u = 9) := by
  have choices : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨
      u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by
    clear hb hc hT hR et er eq support
    omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases b hb with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at er <;> subst r <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at eq <;> subst q <;>
    simp [FiveNextRows,NineFiveNextSupport] at hU hT hR support ⊢

private theorem five_next_predecessor_scalar (p u n : Nat)
    (hp : p ≤ 18) (hn : n ≤ 1) (high : (p + n) / 10 = 1)
    (he : u = p % 10) (hu : u = 0 ∨ u = 1 ∨ u = 4 ∨ u = 9) :
    p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 14 := by
  have hlo : 9 ≤ p := by
    clear he hu
    omega
  rcases hu with hu0 | hu1 | hu4 | hu9
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  · exact Or.inl (by omega)

private theorem four_transfer_matched (p a low alpha beta delta : Nat)
    (hlo : 9 ≤ p) (hhi : p ≤ 11)
    (h : CarryTransfer 4 a low alpha beta delta p) :
    a = p - 4 + 9 * beta ∧ low = beta := by
  rcases h with normal | lower | upper
  · exact ⟨by have balance := normal.1; omega,normal.2⟩
  · have impossible := lower.2.2.2.2.2
    omega
  · have impossible := upper.2.2.2.2.2
    omega

private theorem four_transfer_upper (a low alpha beta delta : Nat)
    (ha : a ≤ 18) (hbeta : beta ≤ 1)
    (hlow : low = (a + alpha) / 10)
    (h : CarryTransfer 4 a low alpha beta delta 14) :
    a = 9 ∧ low = 0 ∧ alpha = 0 ∧ beta = 1 ∧ delta = 1 := by
  rcases h with normal | lower | upper
  · have balance := normal.1
    have loweq := normal.2
    rcases bit_cases beta hbeta with rfl | rfl <;> omega
  · have impossible := lower.2.2.2.2.2
    omega
  · exact ⟨upper.1,upper.2.2.2.2.1,upper.2.1,upper.2.2.1,upper.2.2.2.1⟩

theorem same_u26_nine_one_nine_five_next_ports
    (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    ((((((((((((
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
      ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 37) := by
  have current := same_u26_nine_one_nine_eighteen_five_return
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen u33twelve q3418 q355
  obtain ⟨u3618,t3617,r3614,q369,p369,match36,v38,l40,pl370,ph361,ph371,
    ul371,tl371,rl371,uh370,th370,rh370,ql360,ql370,b36,bl361,cl360,bh361,ch361,_oldFrame⟩ :=
    current.2 q30nine u31nine q32eighteen u33twelve q3418 q355
  clear current _oldFrame
  have future := nine_after_five_next_support (Q U L) L 36 hQ hB
    (by omega) hcQ hcB hcC hsmall q369 ql360 b36 bl361 cl360 ch361
  obtain ⟨qSupport,bl371,nineFuture⟩ := future
  have ub38 := row_bit U L (L - 38) hU (Nat.sub_le _ _)
  have tb38 := row_bit (T U L) L (L - 38) hT (Nat.sub_le _ _)
  have rb38 := row_bit (R U L) L (L - 38) hR (Nat.sub_le _ _)
  have highU : (U 37 + carry U (L - 38)) / 10 = 0 := by
    simpa only [uh370] using (row_high U L 37 hU (by omega)).symm
  have highT : (T U L 37 + carry (T U L) (L - 38)) / 10 = 0 := by
    simpa only [th370] using (row_high (T U L) L 37 hT (by omega)).symm
  have highR : (R U L 37 + carry (R U L) (L - 38)) / 10 = 0 := by
    simpa only [rh370] using (row_high (R U L) L 37 hR (by omega)).symm
  have et : T U L 37 = (U 37 + 1) % 10 + (U 37 + carry U (L - 38)) % 10 := by
    simpa only [ul371] using row_ng U L 37 hU (by omega) hcU
  have er : R U L 37 = (T U L 37 + 1) % 10 + (T U L 37 + carry (T U L) (L - 38)) % 10 := by
    simpa only [tl371] using row_ng (T U L) L 37 hT (by omega) hcT
  have eq : Q U L 37 = (R U L 37 + 1) % 10 + (R U L 37 + carry (R U L) (L - 38)) % 10 := by
    simpa only [rl371] using row_ng (R U L) L 37 hR (by omega) hcR
  obtain ⟨rows37,choicesU⟩ := five_next_triple_scalar _ _ _ _ _ _ _
    ub38 tb38 rb38 highU highT highR et er eq qSupport
  have pn38 := row_bit P W (W - 38) hP (Nat.sub_le _ _)
  have highP : (P 37 + carry P (W - 38)) / 10 = 1 := by
    simpa only [ph371] using (row_high P W 37 hP (by omega)).symm
  have emitP : U 37 = P 37 % 10 := by
    have he := row_grow P W 36 hP (by omega) hGrowP
    rw [hPU 37 (by omega),p369,pl370,ph371] at he
    simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using he
  have pCases := five_next_predecessor_scalar _ _ _ (hP.2.2.1 37 (by omega)) pn38 highP emitP choicesU
  have pLower : 9 ≤ P 37 := by
    have high := highP
    omega
  have transfer := same_matched_ancestor_transfer A P V 36 4 hA (by omega) hGrowA hAP (by decide) match36
  have normal : P 37 ≤ 11 → Matched A V 37 (P 37 - 4) := by
    intro pUpper
    exact four_transfer_matched _ _ _ _ _ _ pLower pUpper transfer
  have upper : P 37 = 14 → A 37 = 9 ∧ carry A 38 = 0 ∧
      carry A (V - 36) = 0 ∧ carry A (V - 37) = 1 ∧ carry A (V - 38) = 1 := by
    intro p14
    have fixed : CarryTransfer 4 (A 37) (carry A 38) (carry A (V - 36))
        (carry A (V - 37)) (carry A (V - 38)) 14 := by
      simpa only [p14] using transfer
    have low : carry A 38 = (A 37 + carry A (V - 36)) / 10 := by
      simpa only [match36.2] using row_low A 37
    exact four_transfer_upper _ _ _ _ _ (hA.2.2.1 37 (by omega))
      (row_bit A V (V - 37) hA (Nat.sub_le _ _)) low fixed
  have room : 38 < V := by
    by_cases pUpper : P 37 ≤ 11
    · exact matched_terminal_room A V 37 (P 37 - 4) (by omega)
        (Nat.le_of_eq hA0) hGrowA (normal pUpper)
    · have p14 : P 37 = 14 := by
        rcases pCases with p9 | p10 | p11 | p14 <;> omega
      have low0 := (upper p14).2.1
      by_cases veq : V = 38
      · rw [veq] at hGrowA
        exact False.elim ((by decide : (0 : Nat) ≠ 1) (low0.symm.trans hGrowA))
      · omega
  have pl38 : carry P 38 = P 37 / 10 := by rw [row_low P 37,pl370,Nat.add_zero]
  have notStandard : ¬ P196.Research.FutureNineFrame.Frame (Q U L) L 37 := by
    intro old
    have low1 := (nineFuture old.1).2.2
    have low0 := old.2.2.2.2.2
    exact (by decide : (0 : Nat) ≠ 1) (low0.symm.trans low1)
  exact ⟨rows37,choicesU,pCases,normal,upper,by omega,by omega,
    pl38,bl371,nineFuture,notStandard⟩

#print axioms nine_after_five_next_support
#print axioms same_u26_nine_one_nine_five_next_ports
end P196.Research.NormalSixteenFiveNextPorts
