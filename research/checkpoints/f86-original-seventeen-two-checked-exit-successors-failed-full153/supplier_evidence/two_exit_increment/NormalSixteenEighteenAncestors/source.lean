import NormalSixteenEighteenNineExclusion

namespace P196.Research.NormalSixteenEighteenAncestors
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

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem selected_eighteen_row (u t r a b c : Nat)
    (h : NineReturnRows u t r 18 a b c) :
    u = 6 ∧ t = 14 ∧ r = 8 ∧ a = 1 ∧ b = 0 ∧ c = 1 := by
  unfold NineReturnRows at h
  omega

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

private theorem zero_carry_upper (u a : Nat) (h : (u + a) / 10 = 0) : u ≤ 9 := by
  omega

private theorem after_eighteen_bounds (u t r q a b c : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (highU : (u + a) / 10 = 1) (highT : (t + b) / 10 = 0)
    (highR : (r + c) / 10 = 1)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = (t + 1) % 10 + (t + b) % 10)
    (eq : q = r % 10 + (r + c) % 10) (notNine : q ≠ 9) :
    12 ≤ u ∧ u ≤ 14 := by
  have lo9 : 9 ≤ u := by
    clear highT highR et er eq notNine
    omega
  have tHi : t ≤ 9 := zero_carry_upper t b highT
  have uNot9 : u ≠ 9 := by
    intro u9
    have a1 : a = 1 := by
      clear highT highR et er eq notNine
      omega
    have t9 : t = 9 := by
      rw [u9,a1] at et
      exact et
    have b0 : b = 0 := by
      clear highU highR et er eq notNine
      omega
    have r9 : r = 9 := by
      rw [t9,b0] at er
      exact er
    have c1 : c = 1 := by
      clear highU highT et er eq notNine
      omega
    have q9 : q = 9 := by
      rw [r9,c1] at eq
      exact eq
    exact notNine q9
  have lo10 : 10 ≤ u := by
    clear highT highR et er eq notNine
    omega
  have upper : u ≤ 14 := by
    clear highR er eq notNine
    omega
  have lower : 12 ≤ u := by
    clear eq notNine
    by_cases small : u ≤ 11
    · have tSmall : t ≤ 3 := by
        clear highR er
        have uCases : u = 10 ∨ u = 11 := by omega
        have aCases : a = 0 ∨ a = 1 := by omega
        rcases uCases with uCase | uCase <;>
          rcases aCases with aCase | aCase <;>
          subst u a <;> simp at et <;> omega
      have oneSmall : t + 1 < 10 := by omega
      have bitSmall : t + b < 10 := by omega
      have rSmall : r ≤ 8 := by
        rw [Nat.mod_eq_of_lt oneSmall, Nat.mod_eq_of_lt bitSmall] at er
        omega
      have lastSmall : r + c < 10 := by omega
      have zero : (r + c) / 10 = 0 := Nat.div_eq_of_lt lastSmall
      omega
    · omega
  exact ⟨lower,upper⟩

private theorem incoming_small_ancestor (p u : Nat)
    (hp : p ≤ 9) (huLo : 12 ≤ u) (huHi : u ≤ 14)
    (he : u = (p + 1) % 10 + 9) :
    2 ≤ p ∧ p ≤ 4 ∧ u = p + 10 := by
  omega

private theorem three_transfer_ports (a low alpha beta delta p : Nat)
    (hbeta : beta ≤ 1) (hdelta : delta ≤ 1)
    (hpLo : 2 ≤ p) (hpHi : p ≤ 4)
    (hcut : beta = (a + delta) / 10)
    (hTransfer : CarryTransfer 3 a low alpha beta delta p) :
    (p = 2 ∧ a = 9 ∧ alpha = 1 ∧ beta = 0 ∧ delta = 0 ∧ low = 1) ∨
      (3 ≤ p ∧ a = p - 3 + 9 * beta ∧ low = beta) := by
  rcases hTransfer with normal | lower | upper
  · obtain ⟨balance,same⟩ := normal
    have p3 : 3 ≤ p := by
      by_cases p2 : p = 2
      · have a8 : a = 8 := by omega
        have beta1 : beta = 1 := by omega
        have small : a + delta < 10 := by omega
        have zero : (a + delta) / 10 = 0 := Nat.div_eq_of_lt small
        omega
      · omega
    exact Or.inr ⟨p3,by omega,same⟩
  · obtain ⟨a9,alpha1,beta0,delta0,low1,pred⟩ := lower
    exact Or.inl ⟨by omega,a9,alpha1,beta0,delta0,low1⟩
  · obtain ⟨_a9,_alpha0,_beta1,_delta1,_low0,p13⟩ := upper
    omega

theorem same_u26_nine_one_nine_eighteen_ancestor_ports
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
    ((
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
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L))) := by
  have current := same_u26_nine_one_nine_eighteen_excludes_nine
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU
    hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25
    hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen
  have qNotNine := current.2 q30nine u31nine q32eighteen
  have repeated := current.1
  obtain ⟨_a31,p31,v34,l36,_ql32,row32,six,_nine32⟩ := repeated.2 q30nine u31nine
  have selected : NineReturnRows (U 32) (T U L 32) (R U L 32) 18
      (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33)) := by
    simpa only [q32eighteen] using row32
  obtain ⟨u32,t32,r32,uh33,th33,rh33⟩ := selected_eighteen_row _ _ _ _ _ _ selected
  obtain ⟨p32,match32,ph32⟩ := six u32
  obtain ⟨_uLo,_uHi,pl31,_row18,_row9,_widths,_qRoom⟩ := repeated.1.1.1.1.1.1.2
  clear current repeated row32 selected six _nine32 _row18 _row9 _widths _qRoom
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
  have highU : (U 33 + carry U (L - 34)) / 10 = 1 := by
    have he : carry U (L - 33) = (U 33 + carry U (L - 34)) / 10 := row_high U L 33 hU (by omega)
    exact he.symm.trans uh33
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
  obtain ⟨uLo,uHi⟩ := after_eighteen_bounds _ _ _ _ _ _ _
    (hU.2.2.1 33 (by omega)) ub34 tb34 rb34 highU highT highR et er eq qNotNine
  have pl32 : carry P 32 = 1 := by rw [row_low P 31,p31,pl31]
  have pl33 : carry P 33 = 1 := by rw [row_low P 32,p32,pl32]
  have pb33 := row_bit P W (W - 33) hP (Nat.sub_le _ _)
  have ph33 : carry P (W - 33) = 0 := by
    have he : carry P (W - 32) = (P 32 + carry P (W - 33)) / 10 := row_high P W 32 hP (by omega)
    rw [ph32,p32] at he
    omega
  have highP : (P 33 + carry P (W - 34)) / 10 = 0 := by
    have he : carry P (W - 33) = (P 33 + carry P (W - 34)) / 10 := row_high P W 33 hP (by omega)
    exact he.symm.trans ph33
  have pHi : P 33 ≤ 9 := zero_carry_upper _ _ highP
  have ep : U 33 = (P 33 + 1) % 10 + 9 := by
    calc
      U 33 = nextColumns P W 33 := (hPU 33 (by omega)).symm
      _ = (P 33 + carry P 33) % 10 + (P 32 + carry P (W - 33)) % 10 := row_grow P W 32 hP (by omega) hGrowP
      _ = (P 33 + 1) % 10 + 9 := by rw [pl33,p32,ph33]
  obtain ⟨pLo,pUpper,sameU⟩ := incoming_small_ancestor _ _ pHi uLo uHi ep
  have transfer : CarryTransfer 3 (A 33) (carry A 34) (carry A (V - 32))
      (carry A (V - 33)) (carry A (V - 34)) (P 33) :=
    same_matched_ancestor_transfer A P V 32 3 hA (by omega) hGrowA hAP (by decide) match32
  have ab33 := row_bit A V (V - 33) hA (Nat.sub_le _ _)
  have ab34 := row_bit A V (V - 34) hA (Nat.sub_le _ _)
  have aCut : carry A (V - 33) = (A 33 + carry A (V - 34)) / 10 := row_high A V 33 hA (by omega)
  have ports := three_transfer_ports _ _ _ _ _ _ ab33 ab34 pLo pUpper aCut transfer
  refine ⟨uLo,uHi,sameU,pl33,ph33,?_⟩
  rcases ports with lower | normal
  · obtain ⟨p2,a9,alpha1,beta0,delta0,low1⟩ := lower
    exact Or.inl ⟨by omega,p2,a9,alpha1,beta0,delta0,low1⟩
  · obtain ⟨p3,balanced,same⟩ := normal
    have choices : P 33 = 3 ∨ P 33 = 4 := by omega
    rcases choices with three | four
    · have match33 : Matched A V 33 0 := by
        constructor
        · simpa only [three,Nat.reduceSub,Nat.zero_add] using balanced
        · exact same
      have room := matched_terminal_room A V 33 0 (by omega) (by omega) hGrowA match33
      have v35 : 35 ≤ V := by omega
      have l37 : 37 ≤ L := by omega
      exact Or.inr (Or.inl ⟨by omega,three,by simpa only [Nat.zero_add] using match33.1,same,v35,l37⟩)
    · have match33 : Matched A V 33 1 := by
        constructor
        · simpa only [four,Nat.reduceSub] using balanced
        · exact same
      have room := matched_terminal_room A V 33 1 (by omega) (by omega) hGrowA match33
      have v35 : 35 ≤ V := by omega
      have l37 : 37 ≤ L := by omega
      exact Or.inr (Or.inr ⟨by omega,four,match33.1,same,v35,l37⟩)

#print axioms same_u26_nine_one_nine_eighteen_ancestor_ports
end P196.Research.NormalSixteenEighteenAncestors
