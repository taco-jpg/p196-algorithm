import NormalSixteenEighteenFutureSupport

namespace P196.Research.NormalSixteenEighteenFiveExclusion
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
private theorem incoming_after_two (P U : Nat → Nat) (W i : Nat)
    (hP : Admissible W P) (hi : i + 1 < W) (hg : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j) (hp : P i = 2) :
    carry P (i + 1) = 0 ∧
    U (i + 1) = P (i + 1) % 10 + 2 + carry P (W - (i + 1)) ∧
    U (i + 1) ≤ 12 := by
  have pl : carry P (i + 1) = 0 := by
    have bit := row_bit P W i hP (by omega)
    calc
      carry P (i + 1) = (P i + carry P i) / 10 := row_low P i
      _ = 0 := by rw [hp]; exact Nat.div_eq_of_lt (by omega)
  have back := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  have eu : U (i + 1) = P (i + 1) % 10 + 2 + carry P (W - (i + 1)) := by
    have he := row_grow P W i hP hi hg
    rw [hPU (i + 1) (by omega),pl,hp,Nat.add_zero] at he
    have rem : (2 + carry P (W - (i + 1))) % 10 =
        2 + carry P (W - (i + 1)) := Nat.mod_eq_of_lt (by omega)
    rw [rem] at he
    simpa only [Nat.add_assoc] using he
  have rem := Nat.mod_lt (P (i + 1)) (by decide : 0 < 10)
  exact ⟨pl,eu,by omega⟩

private theorem two_high_cuts_impossible (u t a b : Nat)
    (hu : u ≤ 12) (ha : a ≤ 1) (hb : b ≤ 1)
    (highU : (u + a) / 10 = 1) (highT : (t + b) / 10 = 1)
    (et : t = (u + 1) % 10 + (u + a) % 10) : False := by
  have lo : 9 ≤ u := by
    clear highT et
    omega
  have choices : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 := by omega
  rcases choices with rfl | rfl | rfl | rfl <;>
    rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases b hb with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] at et <;> subst t <;>
    simp at highU highT

private theorem selected_five_port (u t r a b c : Nat)
    (rows : EighteenFutureRows u t r 5 a b c) : u = 12 ∧ a = 1 ∧ b = 1 := by
  unfold EighteenFutureRows at rows
  omega

private theorem twelve_without_five (t r q a b c : Nat)
    (rows : EighteenFutureRows 12 t r q a b c) (notFive : q ≠ 5) :
    q = 0 ∧ b = 1 := by
  unfold EighteenFutureRows at rows
  omega

private theorem boundary_two_output (P : Nat → Nat) (W i u : Nat)
    (hP : Admissible W P) (hW : W = i + 2) (p0 : P 0 = 10)
    (eu : u = P (i + 1) % 10 + 2 + carry P (W - (i + 1))) : u = 3 := by
  have hind : W - 1 - (i + 1) = 0 := by omega
  have pn : P (i + 1) = 10 := by
    have he := hP.2.2.2.1 (i + 1) (by omega)
    simpa only [hind,p0] using he
  have low1 : carry P 1 = 1 := by
    calc
      carry P 1 = (P 0 + carry P 0) / 10 := row_low P 0
      _ = 1 := by
        have low0 : carry P 0 = 0 := rfl
        rw [p0,low0]
  have index : W - (i + 1) = 1 := by omega
  simpa only [pn,index,low1,Nat.reduceMod,Nat.reduceAdd] using eu

private theorem three_output_not_high (t a b : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (et : t = 4 + (3 + a) % 10) (highT : (t + b) / 10 = 1) : False := by
  have rem : (3 + a) % 10 = 3 + a := Nat.mod_eq_of_lt (by omega)
  rw [rem] at et
  have small : t + b < 10 := by omega
  have zero : (t + b) / 10 = 0 := Nat.div_eq_of_lt small
  omega

theorem same_u26_nine_one_nine_eighteen_excludes_five
    (A P U : Nat → Nat) (V W L : Nat) (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hB : Admissible (L + 1) (nextColumns (Q U L) L)) (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) (hGrowA : carry A V = 1) (hGrowP : carry P W = 1) (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i) (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24)) (hAl25 : carry A 25 = carry A (V - 24)) (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1) (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0) (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0) (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9) (hU24 : U 24 = 17) (hT24 : T U L 24 = 14) (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9) (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9) (hUh26 : carry U (L - 26) = 0) (hTh26 : carry (T U L) (L - 26) = 0) (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) (hNine : U 29 = 9) :
    ((((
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
        U 34 = P 34 % 10 + 2 + carry P (W - 34) ∧ U 34 ≤ 12)) := by
  have current := same_u26_nine_one_nine_eighteen_future_support
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU
    hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25
    hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen
  obtain ⟨_bh33,_ch33,_bl33,_cl33,_support,rows33⟩ := current.2 q30nine u31nine q32eighteen
  obtain ⟨_ulo,_uhi,sameU,_pl33,_ph33,ports⟩ := current.1.2 q30nine u31nine q32eighteen
  obtain ⟨_a31,_p31,v34,l36,_ql32,_row32,_six,_nine32⟩ := current.1.1.1.2 q30nine u31nine
  clear current _support _row32 _six _nine32
  have afterTwelve : U 33 = 12 → P 33 = 2 ∧ carry P 34 = 0 ∧
      U 34 = P 34 % 10 + 2 + carry P (W - 34) ∧ U 34 ≤ 12 := by
    intro u12
    have p2 : P 33 = 2 := by omega
    have next := incoming_after_two P U W 33 hP (by omega) hGrowP hPU p2
    exact ⟨p2,by simpa only [Nat.reduceAdd] using next⟩
  have nextLow : U 33 = 12 → carry U 34 = 1 := by
    intro u12
    have bit := row_bit U L 33 hU (by omega)
    have he : carry U 34 = (U 33 + carry U 33) / 10 := row_low U 33
    rw [u12] at he
    omega
  have noFive : Q U L 33 ≠ 5 := by
    intro q5
    have selected : EighteenFutureRows (U 33) (T U L 33) (R U L 33) 5
        (carry U (L - 34)) (carry (T U L) (L - 34)) (carry (R U L) (L - 34)) := by
      simpa only [q5] using rows33
    obtain ⟨u12,uh34,th34⟩ := selected_five_port _ _ _ _ _ _ selected
    obtain ⟨_p2,_lowP,_eu,uBound⟩ := afterTwelve u12
    have ul34 := nextLow u12
    clear ports rows33 selected
    have ub35 := row_bit U L (L - 35) hU (Nat.sub_le _ _)
    have tb35 := row_bit (T U L) L (L - 35) hT (Nat.sub_le _ _)
    have highU : (U 34 + carry U (L - 35)) / 10 = 1 := by
      have he : carry U (L - 34) = (U 34 + carry U (L - 35)) / 10 := row_high U L 34 hU (by omega)
      exact he.symm.trans uh34
    have highT : (T U L 34 + carry (T U L) (L - 35)) / 10 = 1 := by
      have he : carry (T U L) (L - 34) = (T U L 34 + carry (T U L) (L - 35)) / 10 := row_high (T U L) L 34 hT (by omega)
      exact he.symm.trans th34
    have et : T U L 34 = (U 34 + 1) % 10 + (U 34 + carry U (L - 35)) % 10 := by
      have he : T U L 34 = (U 34 + carry U 34) % 10 + (U 34 + carry U (L - 35)) % 10 := row_ng U L 34 hU (by omega) hcU
      simpa only [ul34] using he
    exact two_high_cuts_impossible _ _ _ _ uBound ub35 tb35 highU highT et
  have twelveRow : U 33 = 12 → Q U L 33 = 0 ∧ carry (T U L) (L - 34) = 1 := by
    intro u12
    have selected : EighteenFutureRows 12 (T U L 33) (R U L 33) (Q U L 33)
        (carry U (L - 34)) (carry (T U L) (L - 34)) (carry (R U L) (L - 34)) := by
      simpa only [u12] using rows33
    exact twelve_without_five _ _ _ _ _ _ selected noFive
  clear rows33
  have v35 : 35 ≤ V := by
    rcases ports with lower | middle | upper
    · obtain ⟨u12,_p2,_a9,_ah32,_ah33,_ah34,_al34⟩ := lower
      by_cases edge : V = 34
      · have w35 : W = 35 := by omega
        obtain ⟨_q0,th34⟩ := twelveRow u12
        obtain ⟨_p2',_pl34,eu,_bound⟩ := afterTwelve u12
        have p0 : P 0 = 10 := by
          have he := folded_emission_overflow A V 0 (by omega) hGrowA
          have al0 : carry A 0 = 0 := rfl
          rw [hAP 0 (by omega),hA0,al0,Nat.sub_zero] at he
          simpa [extended,hGrowA] using he
        have u3 : U 34 = 3 := boundary_two_output P W 33 (U 34) hP w35 p0 eu
        have ul34 := nextLow u12
        have ub35 := row_bit U L (L - 35) hU (Nat.sub_le _ _)
        have tb35 := row_bit (T U L) L (L - 35) hT (Nat.sub_le _ _)
        have highT : (T U L 34 + carry (T U L) (L - 35)) / 10 = 1 := by
          have he : carry (T U L) (L - 34) = (T U L 34 + carry (T U L) (L - 35)) / 10 := row_high (T U L) L 34 hT (by omega)
          exact he.symm.trans th34
        have et : T U L 34 = 4 + (3 + carry U (L - 35)) % 10 := by
          have he : T U L 34 = (U 34 + carry U 34) % 10 + (U 34 + carry U (L - 35)) % 10 := row_ng U L 34 hU (by omega) hcU
          simpa only [u3,ul34,Nat.reduceAdd,Nat.reduceMod] using he
        exact False.elim (three_output_not_high _ _ _ ub35 tb35 et highT)
      · omega
    · exact middle.2.2.2.2.1
    · exact upper.2.2.2.2.1
  refine ⟨noFive,v35,by omega,?_⟩
  intro u12
  exact ⟨(twelveRow u12).1,afterTwelve u12⟩

#print axioms same_u26_nine_one_nine_eighteen_excludes_five
end P196.Research.NormalSixteenEighteenFiveExclusion
