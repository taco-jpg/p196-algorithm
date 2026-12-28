import NormalSixteenEighteenAncestors

namespace P196.Research.NormalSixteenEighteenFutureSupport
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
private theorem two_bits_small (a b : Nat) (ha : a≤1) (hb : b≤1) : a+b<10 := by omega

private theorem nine_small_forces_both (b c z : Nat) (hb : b≤1) (hc : c≤1)
    (hz : z=9+(9+b)%10) (hd : z%10+(z+c)%10≤9) : b=1 ∧ c=1 ∧ z=9 := by
  rcases bit_cases b hb with rfl | rfl <;> rcases bit_cases c hc with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hz <;> subst z <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at hd <;> omega

private theorem current_nine_port (t r q a b c : Nat)
    (h : NineNextRows 9 t r q a b c) :
    t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 0 := by
  unfold NineNextRows at h
  omega

private theorem selected_eighteen_row (u t r a b c : Nat)
    (h : NineReturnRows u t r 18 a b c) :
    u = 6 ∧ t = 14 ∧ r = 8 ∧ a = 1 ∧ b = 0 ∧ c = 1 := by
  unfold NineReturnRows at h
  omega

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

theorem future_nine_eighteen_successor_support (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i + 2 < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hqi : q i = 9) (hqn : q (i + 1) = 18)
    (hql : carry q i = 1) (hBi : nextColumns q L i = 0)
    (hBl : carry (nextColumns q L) i = 0) :
    carry (nextColumns q L) ((L + 1) - (i + 2)) = 1 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) ((L + 1) - (i + 2)) = 1 ∧
    carry (nextColumns q L) (i + 2) = 0 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) (i + 2) = 0 ∧
    (nextColumns q L (i + 2) = 9 ∨
      (14 ≤ nextColumns q L (i + 2) ∧ nextColumns q L (i + 2) ≤ 17)) ∧
    (q (i + 2) = 0 ∨ (5 ≤ q (i + 2) ∧ q (i + 2) ≤ 9) ∨
      (14 ≤ q (i + 2) ∧ q (i + 2) ≤ 17)) := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  change B i = 0 at hBi
  change carry B i = 0 at hBl
  have hC : Admissible (L + 1) C := by
    simpa only [C,nextWidth,hB0,if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have hi0 : i < L := by omega
  have hi1 : i + 1 < L := by omega
  have hiB : i < L + 1 := Nat.lt.step hi0
  have hi1B : i + 1 < L + 1 := Nat.lt.step hi1
  have hi2B : i + 2 < L + 1 := Nat.lt.step hi
  have qb2 := row_bit q L (L - (i + 2)) hq (Nat.sub_le _ _)
  have qh1 : carry q (L - (i + 1)) = 1 := by
    have he := row_high q L (i + 1) hq hi1
    change carry q (L - (i + 1)) = (q (i + 1) + carry q (L - (i + 2))) / 10 at he
    rw [hqn] at he
    exact he.trans (eighteen_high _ qb2)
  have ql1 : carry q (i + 1) = 1 := by rw [row_low q i,hqi,hql]
  have ql2 : carry q (i + 2) = 1 := by
    simpa only [Nat.add_assoc,hqn,ql1] using row_low q (i + 1)
  have b1 : B (i + 1) = 9 := by
    simpa only [hqn,ql1,hqi,qh1,Nat.reduceAdd,Nat.reduceMod] using row_grow q L i hq hi1 hg
  have bl1 : carry B (i + 1) = 0 := by rw [row_low B i,hBi,hBl]
  have bl2 : carry B (i + 2) = 0 := by
    simpa only [Nat.add_assoc,b1,bl1] using row_low B (i + 1)
  have bb1 := row_bit B (L + 1) ((L + 1) - (i + 1)) hB (Nat.sub_le _ _)
  have ci : C i = carry B ((L + 1) - (i + 1)) % 10 := by
    simpa only [hBi,hBl,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using row_ng B (L + 1) i hB hiB hB0
  have cib : C i ≤ 1 := calc
    C i = carry B ((L + 1) - (i + 1)) % 10 := ci
    _ ≤ carry B ((L + 1) - (i + 1)) := Nat.mod_le _ _
    _ ≤ 1 := bb1
  have clb := row_bit C (L + 1) i hC (Nat.le_of_lt hiB)
  have cl1 : carry C (i + 1) = 0 := by
    rw [row_low C i]
    exact Nat.div_eq_of_lt (two_bits_small _ _ cib clb)
  have bb2 := row_bit B (L + 1) ((L + 1) - (i + 2)) hB (Nat.sub_le _ _)
  have cb2 := row_bit C (L + 1) ((L + 1) - (i + 2)) hC (Nat.sub_le _ _)
  have c1 : C (i + 1) = 9 + (9 + carry B ((L + 1) - (i + 2))) % 10 := by
    simpa only [Nat.add_assoc,b1,bl1,Nat.reduceAdd,Nat.reduceMod] using row_ng B (L + 1) (i + 1) hB hi1B hB0
  have d1 : C (i + 1) % 10 + (C (i + 1) + carry C ((L + 1) - (i + 2))) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) (i + 1) hC hi1B hC0
    simp only [Nat.add_assoc,cl1,Nat.add_zero] at he
    rw [← he]
    exact hsmall (i + 1) hi1B
  obtain ⟨bh2,ch2,cn1⟩ := nine_small_forces_both _ _ _ bb2 cb2 c1 d1
  have cl2 : carry C (i + 2) = 0 := by
    simpa only [Nat.add_assoc,cn1,cl1] using row_low C (i + 1)
  have bb3 := row_bit B (L + 1) ((L + 1) - (i + 3)) hB (Nat.sub_le _ _)
  have cb3 := row_bit C (L + 1) ((L + 1) - (i + 3)) hC (Nat.sub_le _ _)
  have highB : (B (i + 2) + carry B ((L + 1) - (i + 3))) / 10 = 1 := by
    have he := row_high B (L + 1) (i + 2) hB hi2B
    simpa only [Nat.add_assoc,bh2] using he.symm
  have highC : (C (i + 2) + carry C ((L + 1) - (i + 3))) / 10 = 1 := by
    have he := row_high C (L + 1) (i + 2) hC hi2B
    simpa only [Nat.add_assoc,ch2] using he.symm
  have c2 : C (i + 2) = B (i + 2) % 10 +
      (B (i + 2) + carry B ((L + 1) - (i + 3))) % 10 := by
    simpa only [Nat.add_assoc,bl2,Nat.add_zero] using row_ng B (L + 1) (i + 2) hB hi2B hB0
  have d2 : C (i + 2) % 10 + (C (i + 2) + carry C ((L + 1) - (i + 3))) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) (i + 2) hC hi2B hC0
    simp only [Nat.add_assoc,cl2,Nat.add_zero] at he
    rw [← he]
    exact hsmall (i + 2) hi2B
  have profile := high_small_successor _ _ _ _ (hB.2.2.1 (i + 2) hi2B) bb3 cb3 highB highC c2 d2
  have qb3 := row_bit q L (L - (i + 3)) hq (Nat.sub_le _ _)
  have qcut : carry q (L - (i + 2)) = (q (i + 2) + carry q (L - (i + 3))) / 10 := by
    simpa only [Nat.add_assoc] using row_high q L (i + 2) hq hi
  have b2 : B (i + 2) = (q (i + 2) + 1) % 10 + (18 + carry q (L - (i + 2))) % 10 := by
    simpa only [Nat.add_assoc,ql2,hqn] using row_grow q L (i + 1) hq hi hg
  have support := growing_eighteen_support _ _ _ _ (hq.2.2.1 (i + 2) hi) qb2 qb3 qcut b2 profile
  exact ⟨bh2,ch2,bl2,cl2,profile,support⟩

def EighteenFutureRows (u t r q a b c : Nat) : Prop :=
    (
    (u = 12 ∧ t = 4 ∧ r = 10 ∧ q = 0 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
    (u = 12 ∧ t = 5 ∧ r = 12 ∧ q = 5 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
    (u = 13 ∧ t = 6 ∧ r = 13 ∧ q = 6 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
    (u = 13 ∧ t = 6 ∧ r = 13 ∧ q = 7 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
    (u = 13 ∧ t = 6 ∧ r = 14 ∧ q = 8 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
    (u = 14 ∧ t = 8 ∧ r = 17 ∧ q = 14 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
    (u = 14 ∧ t = 8 ∧ r = 17 ∧ q = 15 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
    (u = 14 ∧ t = 8 ∧ r = 18 ∧ q = 16 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
    (u = 14 ∧ t = 8 ∧ r = 18 ∧ q = 17 ∧ a = 0 ∧ b = 1 ∧ c = 1))

private theorem eighteen_following_rows (u t r q a b c : Nat)
    (ulo : 12 ≤ u) (uhi : u ≤ 14) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (highT : (t + b) / 10 = 0) (highR : (r + c) / 10 = 1)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = (t + 1) % 10 + (t + b) % 10)
    (eq : q = r % 10 + (r + c) % 10)
    (support : q = 0 ∨ (5 ≤ q ∧ q ≤ 8) ∨ (14 ≤ q ∧ q ≤ 17)) :
    EighteenFutureRows u t r q a b c := by
  have choices : u = 12 ∨ u = 13 ∨ u = 14 := by omega
  rcases choices with rfl | rfl | rfl <;>
    rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases b hb with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;>
    simp only [Nat.reduceMod,Nat.reduceAdd] at et <;> subst t <;>
    simp only [Nat.reduceMod,Nat.reduceAdd] at er <;> subst r <;>
    simp only [Nat.reduceMod,Nat.reduceAdd] at eq <;> subst q <;>
    simp [EighteenFutureRows] at highT highR support ⊢

theorem same_u26_nine_one_nine_eighteen_future_support
    (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    (((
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
        (carry U (L - 34)) (carry (T U L) (L - 34)) (carry (R U L) (L - 34))) := by
  have current := same_u26_nine_one_nine_eighteen_ancestor_ports
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU
    hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25
    hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen
  obtain ⟨uLo,uHi,_sameU,_pl33,_ph33,_ports⟩ := current.2 q30nine u31nine q32eighteen
  have qNotNine := current.1.2 q30nine u31nine q32eighteen
  have repeated := current.1.1
  obtain ⟨_a31,_p31,_v34,l36,_ql32,row32,_six,_nine32⟩ := repeated.2 q30nine u31nine
  have selected32 : NineReturnRows (U 32) (T U L 32) (R U L 32) 18
      (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33)) := by
    simpa only [q32eighteen] using row32
  obtain ⟨u32,t32,r32,_uh33,th33,rh33⟩ := selected_eighteen_row _ _ _ _ _ _ selected32
  have row31 := repeated.1.1.2 q30nine
  have selected31 : NineNextRows 9 (T U L 31) (R U L 31) (Q U L 31)
      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)) := by
    simpa only [u31nine] using row31
  obtain ⟨_t31,_r31,q31,_uh32,_th32,_rh32⟩ := current_nine_port _ _ _ _ _ _ selected31
  obtain ⟨ql31,b31,bl31,_cl31,_q3,_q8,_q12,_q17,_next⟩ :=
    repeated.1.1.1.1.1.2 q30nine q31
  clear current repeated row32 selected32 row31 selected31 _ports _six _nine32 _next
  have qb33 := row_bit (Q U L) L (L - 33) hQ (Nat.sub_le _ _)
  have qh32 : carry (Q U L) (L - 32) = 1 := by
    have he : carry (Q U L) (L - 32) = (Q U L 32 + carry (Q U L) (L - 33)) / 10 :=
      row_high (Q U L) L 32 hQ (by omega)
    rw [q32eighteen] at he
    exact he.trans (eighteen_high _ qb33)
  have qh31 : carry (Q U L) (L - 31) = 1 := by
    have he : carry (Q U L) (L - 31) = (Q U L 31 + carry (Q U L) (L - 32)) / 10 :=
      row_high (Q U L) L 31 hQ (by omega)
    rw [q31,qh32] at he
    exact he
  have b31zero : nextColumns (Q U L) L 31 = 0 := by
    simpa only [qh31] using b31
  obtain ⟨bh33,ch33,bl33,cl33,_bSupport,qSupport⟩ :=
    future_nine_eighteen_successor_support (Q U L) L 31 hQ hB (by omega)
      hcQ hcB hcC hsmall q31 q32eighteen ql31 b31zero bl31
  change Q U L 33 = 0 ∨ (5 ≤ Q U L 33 ∧ Q U L 33 ≤ 9) ∨
    (14 ≤ Q U L 33 ∧ Q U L 33 ≤ 17) at qSupport
  have support : Q U L 33 = 0 ∨ (5 ≤ Q U L 33 ∧ Q U L 33 ≤ 8) ∨
      (14 ≤ Q U L 33 ∧ Q U L 33 ≤ 17) := by
    rcases qSupport with zero | small | large
    · exact Or.inl zero
    · exact Or.inr (Or.inl ⟨small.1,by omega⟩)
    · exact Or.inr (Or.inr large)
  have ul32 := row_bit U L 32 hU (by omega)
  have tl32 := row_bit (T U L) L 32 hT (by omega)
  have rl32 := row_bit (R U L) L 32 hR (by omega)
  have ul33 : carry U 33 = 0 := by
    have he : carry U 33 = (U 32 + carry U 32) / 10 := row_low U 32
    rw [u32] at he
    omega
  have tl33 : carry (T U L) 33 = 1 := by
    have he : carry (T U L) 33 = (T U L 32 + carry (T U L) 32) / 10 := row_low (T U L) 32
    rw [t32] at he
    omega
  have rl33 : carry (R U L) 33 = 0 := by
    have he : carry (R U L) 33 = (R U L 32 + carry (R U L) 32) / 10 := row_low (R U L) 32
    rw [r32] at he
    omega
  have ub34 := row_bit U L (L - 34) hU (Nat.sub_le _ _)
  have tb34 := row_bit (T U L) L (L - 34) hT (Nat.sub_le _ _)
  have rb34 := row_bit (R U L) L (L - 34) hR (Nat.sub_le _ _)
  have highT : (T U L 33 + carry (T U L) (L - 34)) / 10 = 0 := by
    have he : carry (T U L) (L - 33) = (T U L 33 + carry (T U L) (L - 34)) / 10 := row_high (T U L) L 33 hT (by omega)
    exact he.symm.trans th33
  have highR : (R U L 33 + carry (R U L) (L - 34)) / 10 = 1 := by
    have he : carry (R U L) (L - 33) = (R U L 33 + carry (R U L) (L - 34)) / 10 := row_high (R U L) L 33 hR (by omega)
    exact he.symm.trans rh33
  have et : T U L 33 = U 33 % 10 + (U 33 + carry U (L - 34)) % 10 := by
    have he : T U L 33 = (U 33 + carry U 33) % 10 + (U 33 + carry U (L - 34)) % 10 := row_ng U L 33 hU (by omega) hcU
    simpa only [ul33,Nat.add_zero] using he
  have er : R U L 33 = (T U L 33 + 1) % 10 + (T U L 33 + carry (T U L) (L - 34)) % 10 := by
    have he : R U L 33 = (T U L 33 + carry (T U L) 33) % 10 + (T U L 33 + carry (T U L) (L - 34)) % 10 := row_ng (T U L) L 33 hT (by omega) hcT
    simpa only [tl33] using he
  have eq : Q U L 33 = R U L 33 % 10 + (R U L 33 + carry (R U L) (L - 34)) % 10 := by
    have he : Q U L 33 = (R U L 33 + carry (R U L) 33) % 10 + (R U L 33 + carry (R U L) (L - 34)) % 10 := row_ng (R U L) L 33 hR (by omega) hcR
    simpa only [rl33,Nat.add_zero] using he
  have rows := eighteen_following_rows _ _ _ _ _ _ _ uLo uHi ub34 tb34 rb34 highT highR et er eq support
  exact ⟨bh33,ch33,bl33,cl33,support,rows⟩

#print axioms same_u26_nine_one_nine_eighteen_future_support
end P196.Research.NormalSixteenEighteenFutureSupport
