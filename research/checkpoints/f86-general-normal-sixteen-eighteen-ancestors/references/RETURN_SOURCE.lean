import NormalSixteenNextAncestor
import P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut

namespace P196.Research.NormalSixteenNineReturn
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

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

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

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

def NineReturnRows (u t r q a b c : Nat) : Prop :=
  (u = 6 ∧ t = 14 ∧ r = 8 ∧ q = 18 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (u = 6 ∧ t = 14 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 0)

private theorem current_nine_port (t r q a b c : Nat)
    (h : NineNextRows 9 t r q a b c) :
    t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 0 := by
  unfold NineNextRows at h
  omega

private theorem six_or_nine_from_high_ports (u t r a b c : Nat)
    (hLo : 6 ≤ u) (hHi : u ≤ 9) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : (u + a) / 10 = 0) (hR : (r + c) / 10 = 0)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10) : u = 6 ∨ u = 9 := by
  by_cases hNine : u = 9
  · exact Or.inr hNine
  · left
    have hSmall : u ≤ 8 := by omega
    have sumSmall : u + a < 10 := by omega
    rw [Nat.mod_eq_of_lt (by omega : u + 1 < 10), Nat.mod_eq_of_lt sumSmall] at ht
    have tLo : 10 ≤ t := by omega
    have tHi : t + b < 20 := by omega
    have m0 : t % 10 = t - 10 := by omega
    have m1 : (t + b) % 10 = t + b - 10 := by omega
    rw [m0, m1] at hr
    omega

private theorem tight_incoming_six_or_nine (p n u : Nat)
    (hpLo : 6 ≤ p) (hpHi : p ≤ 16) (hn : n ≤ 1)
    (hu : u = (p + 1) % 10 + 6 + (p + n) / 10)
    (hChoice : u = 6 ∨ u = 9) :
    (u = 6 ∧ p = 9 ∧ n = 0 ∧ (p + n) / 10 = 0) ∨
    (u = 9 ∧ p = 11 ∧ (p + n) / 10 = 1) := by
  by_cases hLow : p ≤ 8
  · have hm : (p + 1) % 10 = p + 1 := Nat.mod_eq_of_lt (by omega)
    have hd : (p + n) / 10 = 0 := Nat.div_eq_of_lt (by omega)
    rw [hm, hd] at hu
    omega
  · by_cases hNine : p = 9
    · subst p
      have hd : (9 + n) / 10 = n := by omega
      rw [hd] at hu
      left
      have un : u = 6 ∧ n = 0 := by omega
      exact ⟨un.1, rfl, un.2, hd.trans un.2⟩
    · have hm : (p + 1) % 10 = p - 9 := by omega
      have hd : (p + n) / 10 = 1 := by omega
      rw [hm, hd] at hu
      right
      exact ⟨by omega, by omega, hd⟩

private theorem sixteen_small_mod (b : Nat) (hb : b ≤ 1) : (16 + b) % 10 = 6 + b := by
  omega

private theorem zero_carry_upper (u a : Nat) (h : (u + a) / 10 = 0) : u ≤ 9 := by
  omega

private theorem return_rows_scalar (u t r q a b c : Nat)
    (hu : u = 6 ∨ u = 9) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (mirror : u = 6 → a = 1)
    (hU : (u + a) / 10 = 0) (hT : (t + b) / 10 = 1) (hR : (r + c) / 10 = 0)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = (r + 1) % 10 + (r + c) % 10) (hNot17 : q ≠ 17) :
    NineReturnRows u t r q a b c := by
  have aa : a = 0 ∨ a = 1 := by
    clear hu hb hc mirror hU hT hR ht hr hq hNot17
    omega
  have bb : b = 0 ∨ b = 1 := by
    clear hu ha hc mirror hU hT hR ht hr hq hNot17 aa
    omega
  have cc : c = 0 ∨ c = 1 := by
    clear hu ha hb mirror hU hT hR ht hr hq hNot17 aa bb
    omega
  rcases hu with rfl | rfl <;>
    rcases aa with rfl | rfl <;> rcases bb with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp [NineReturnRows] at mirror hU hT hR hNot17 ⊢


theorem same_u26_nine_one_nine_repeated_nine_rows
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17)
    (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9)
    (hU24 : U 24 = 17) (hT24 : T U L 24 = 14)
    (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9)
    (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9)
    (hUh26 : carry U (L - 26) = 0)
    (hTh26 : carry (T U L) (L - 26) = 0)
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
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
      (U 32 = 9 → P 32 = 11 ∧ Matched A V 32 5 ∧ carry P (W - 32) = 1)) := by
  have current := same_u26_nine_one_nine_next_ancestor
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU
    hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25
    hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine
  have rows31 := current.1.2 q30nine
  have selected31 : NineNextRows 9 (T U L 31) (R U L 31) (Q U L 31)
      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)) := by
    simpa only [u31nine] using rows31
  obtain ⟨t31, r31, q31, uh32, th32, rh32⟩ := current_nine_port _ _ _ _ _ _ selected31
  obtain ⟨_alo,_ahi,pLo,pHi,uLo,_uHi,_alternative,normalWhen⟩ := current.2 q30nine
  obtain ⟨match32,v34,l36⟩ := normalWhen (Or.inr u31nine)
  obtain ⟨_v33,_l35,a31u,p31a,_match31⟩ := current.1.1.2
  have a31 : A 31 = 6 := by omega
  have p31 : P 31 = 16 := by omega
  have pl31 : carry P 31 = 0 := current.1.1.1.1.1.2.2.2.1
  obtain ⟨ql31,_b31,_bl31,_cl31,_q3,_q8,_q12,not17,_nextNine⟩ :=
    current.1.1.1.1.2 q30nine q31
  obtain ⟨_p25,_v31,_l33,_p28,_p29,_q29,_match29,u30,_p30,_a30,
    _ah29,_ah30,_ah31,_al31,t30,_uh31,ul30,tl30,rl30,_oldRows⟩ :=
    current.1.1.1.1.1.1.1
  have r30 : R U L 30 = 9 := by
    rcases current.1.1.1.1.1.1.2 with eighteen | nine
    · exact False.elim ((by decide : (18 : Nat) ≠ 9) (eighteen.2.1.symm.trans q30nine))
    · exact nine.1
  clear current rows31 selected31 normalWhen _alternative
  have p0 : P 0 = 10 := by
    have he := folded_emission_overflow A V 0 (by omega) hGrowA
    have al0 : carry A 0 = 0 := rfl
    rw [hAP 0 (by omega),hA0,al0,Nat.sub_zero] at he
    simpa [extended,hGrowA] using he
  have ul31 : carry U 31 = 1 := by
    rw [row_low U 30,u30,ul30]
  have tl31 : carry (T U L) 31 = 0 := by
    rw [row_low (T U L) 30,t30,tl30]
  have rl31 : carry (R U L) 31 = 1 := by
    rw [row_low (R U L) 30,r30,rl30]
  have ul32 : carry U 32 = 1 := by rw [row_low U 31,u31nine,ul31]
  have tl32 : carry (T U L) 32 = 0 := by rw [row_low (T U L) 31,t31,tl31]
  have rl32 : carry (R U L) 32 = 1 := by rw [row_low (R U L) 31,r31,rl31]
  have ql32 : carry (Q U L) 32 = 1 := by rw [row_low (Q U L) 31,q31,ql31]
  have ub33 := row_bit U L (L - 33) hU (Nat.sub_le _ _)
  have tb33 := row_bit (T U L) L (L - 33) hT (Nat.sub_le _ _)
  have rb33 := row_bit (R U L) L (L - 33) hR (Nat.sub_le _ _)
  have highU : (U 32 + carry U (L - 33)) / 10 = 0 := by
    have normalized : carry U (L - 32) = (U 32 + carry U (L - 33)) / 10 :=
      row_high U L 32 hU (by omega)
    exact normalized.symm.trans uh32
  have highT : (T U L 32 + carry (T U L) (L - 33)) / 10 = 1 := by
    have normalized : carry (T U L) (L - 32) =
        (T U L 32 + carry (T U L) (L - 33)) / 10 := row_high (T U L) L 32 hT (by omega)
    exact normalized.symm.trans th32
  have highR : (R U L 32 + carry (R U L) (L - 33)) / 10 = 0 := by
    have normalized : carry (R U L) (L - 32) =
        (R U L 32 + carry (R U L) (L - 33)) / 10 := row_high (R U L) L 32 hR (by omega)
    exact normalized.symm.trans rh32
  have et : T U L 32 = (U 32 + 1) % 10 + (U 32 + carry U (L - 33)) % 10 := by
    have normalized : T U L 32 = (U 32 + carry U 32) % 10 +
        (U 32 + carry U (L - 33)) % 10 := row_ng U L 32 hU (by omega) hcU
    rw [ul32] at normalized
    exact normalized
  have er : R U L 32 = T U L 32 % 10 + (T U L 32 + carry (T U L) (L - 33)) % 10 := by
    have normalized : R U L 32 = (T U L 32 + carry (T U L) 32) % 10 +
        (T U L 32 + carry (T U L) (L - 33)) % 10 := row_ng (T U L) L 32 hT (by omega) hcT
    rw [tl32, Nat.add_zero] at normalized
    exact normalized
  have eq : Q U L 32 = (R U L 32 + 1) % 10 + (R U L 32 + carry (R U L) (L - 33)) % 10 := by
    have normalized : Q U L 32 = (R U L 32 + carry (R U L) 32) % 10 +
        (R U L 32 + carry (R U L) (L - 33)) % 10 := row_ng (R U L) L 32 hR (by omega) hcR
    rw [rl32] at normalized
    exact normalized
  have u6 : 6 ≤ U 32 := by simpa only [a31] using uLo
  have u9 : U 32 ≤ 9 := zero_carry_upper _ _ highU
  have uchoices := six_or_nine_from_high_ports _ _ _ _ _ _ u6 u9 ub33 tb33 rb33 highU highR et er
  have pl32 : carry P 32 = 1 := by rw [row_low P 31,p31,pl31]
  have pb32 := row_bit P W (W - 32) hP (Nat.sub_le _ _)
  have pb33 := row_bit P W (W - 33) hP (Nat.sub_le _ _)
  have ph32 : carry P (W - 32) = (P 32 + carry P (W - 33)) / 10 :=
    row_high P W 32 hP (by omega)
  have ep32 : U 32 = (P 32 + 1) % 10 + 6 + (P 32 + carry P (W - 33)) / 10 := by
    have normalized : nextColumns P W 32 = (P 32 + carry P 32) % 10 +
        (P 31 + carry P (W - 32)) % 10 := row_grow P W 31 hP (by omega) hGrowP
    rw [hPU 32 (by omega),pl32,p31,sixteen_small_mod _ pb32,ph32] at normalized
    simpa only [Nat.add_assoc] using normalized
  have pLo6 : 6 ≤ P 32 := by simpa only [a31] using pLo
  have pHi16 : P 32 ≤ 16 := by simpa only [a31] using pHi
  have incoming := tight_incoming_six_or_nine _ _ _ pLo6 pHi16 pb33 ep32 uchoices
  have mirror : U 32 = 6 → carry U (L - 33) = 1 := by
    intro hSix
    have pNine : P 32 = 9 := by
      rcases incoming with six | nine
      · exact six.2.1
      · exact False.elim ((by decide : (6 : Nat) ≠ 9) (hSix.symm.trans nine.1))
    have ph33zero : carry P (W - 33) = 0 := by
      rcases incoming with six | nine
      · exact six.2.2.1
      · exact False.elim ((by decide : (6 : Nat) ≠ 9) (hSix.symm.trans nine.1))
    have pl33 : carry P 33 = 1 := by rw [row_low P 32,pNine,pl32]
    exact P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut.growing_nine_mirror_boundary_forces_high_output_cut
      P U W L 33 hP hU hGrowP hLW.symm
      (fun i hi => hPU i (by omega)) (by decide) (by omega)
      (fun h => (by decide : (10 : Nat) ≠ 9) (p0.symm.trans h)) pNine pl33 ph33zero
  have row32 := return_rows_scalar _ _ _ _ _ _ _ uchoices ub33 tb33 rb33 mirror
    highU highT highR et er eq not17
  have ancestors : (U 32 = 6 → P 32 = 9 ∧ Matched A V 32 3 ∧ carry P (W - 32) = 0) ∧
      (U 32 = 9 → P 32 = 11 ∧ Matched A V 32 5 ∧ carry P (W - 32) = 1) := by
    constructor
    · intro hSix
      rcases incoming with six | nine
      · obtain ⟨_,pNine,_,cut⟩ := six
        exact ⟨pNine, by simpa only [pNine,a31] using match32, ph32.trans cut⟩
      · exact False.elim ((by decide : (6 : Nat) ≠ 9) (hSix.symm.trans nine.1))
    · intro hNine32
      rcases incoming with six | nine
      · exact False.elim ((by decide : (9 : Nat) ≠ 6) (hNine32.symm.trans six.1))
      · obtain ⟨_,pEleven,cut⟩ := nine
        exact ⟨pEleven, by simpa only [pEleven,a31] using match32, ph32.trans cut⟩
  exact ⟨a31,p31,v34,l36,ql32,row32,ancestors.1,ancestors.2⟩


#print axioms same_u26_nine_one_nine_repeated_nine_rows
end P196.Research.NormalSixteenNineReturn
