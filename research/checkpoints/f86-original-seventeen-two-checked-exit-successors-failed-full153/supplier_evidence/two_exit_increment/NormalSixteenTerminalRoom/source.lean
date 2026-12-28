import NormalSixteenEighteenFilter

namespace P196.Research.NormalSixteenTerminalRoom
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

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem one_head_low_carries (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hL : 0 < L) (hU0 : U 0 = 1)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) :
    carry U 1 = 0 ∧ carry (T U L) 1 = 0 ∧ carry (R U L) 1 = 0 := by
  have ul0 : carry U 0 = 0 := rfl
  have tl0 : carry (T U L) 0 = 0 := rfl
  have rl0 : carry (R U L) 0 = 0 := rfl
  have ul1 : carry U 1 = 0 := by rw [row_low U 0,hU0,ul0]
  have ub := row_bit U L (L - 1) hU (Nat.sub_le _ _)
  have tb := row_bit (T U L) L (L - 1) hT (Nat.sub_le _ _)
  have t0 : T U L 0 ≤ 3 := by
    have he : T U L 0 = (1 + 0) % 10 + (1 + carry U (L - 1)) % 10 := by
      simpa only [T,hU0,ul0] using row_ng U L 0 hU hL hcU
    rw [he]
    omega
  have tl1 : carry (T U L) 1 = 0 := by
    calc
      carry (T U L) 1 = (T U L 0 + 0) / 10 := by
        simpa only [tl0] using row_low (T U L) 0
      _ = 0 := Nat.div_eq_of_lt (by omega)
  have r0 : R U L 0 ≤ 7 := by
    have he : R U L 0 = T U L 0 % 10 +
        (T U L 0 + carry (T U L) (L - 1)) % 10 := by
      simpa only [R,tl0,Nat.add_zero] using row_ng (T U L) L 0 hT hL hcT
    rw [he]
    omega
  have rl1 : carry (R U L) 1 = 0 := by
    calc
      carry (R U L) 1 = (R U L 0 + 0) / 10 := by
        simpa only [rl0] using row_low (R U L) 0
      _ = 0 := Nat.div_eq_of_lt (by omega)
  exact ⟨ul1,tl1,rl1⟩

private theorem eighteen_three_all_zero_impossible (t r q : Nat) :
    ¬ EighteenNextRows 3 t r q 0 0 0 := by
  unfold EighteenNextRows
  omega

theorem same_u26_nine_one_nine_has_next_room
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
      Matched A V 31 (A 31)) := by
  have current := same_u26_nine_one_nine_eighteen_next_rows
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  obtain ⟨_low,_high,_pl31,_eighteenSupport,nineSupport,ancestors,_nineRoom⟩ := current.1.1.2
  rcases ancestors with terminal | interior
  · obtain ⟨v31,l33,u3,_p31⟩ := terminal
    have notNine : Q U L 30 ≠ 9 := by
      intro hnine
      have values := nineSupport hnine
      rcases values with four | five | six | nine
      · exact (by decide : (3 : Nat) ≠ 4) (u3.symm.trans four)
      · exact (by decide : (3 : Nat) ≠ 5) (u3.symm.trans five)
      · exact (by decide : (3 : Nat) ≠ 6) (u3.symm.trans six)
      · exact (by decide : (3 : Nat) ≠ 9) (u3.symm.trans nine)
    have q30eighteen : Q U L 30 = 18 := by
      rcases current.1.1.1.2 with eighteen | nine
      · exact eighteen.2.1
      · exact False.elim (notNine nine.2.1)
    have rows := current.2 q30eighteen
    clear current
    have p0 : P 0 = 10 := by
      have he := folded_emission_overflow A V 0 (by omega) hGrowA
      have al0 : carry A 0 = 0 := rfl
      rw [hAP 0 (by omega),hA0,al0,Nat.sub_zero] at he
      simpa [extended,hGrowA] using he
    have u0 : U 0 = 1 := by
      have he := folded_emission_overflow P W 0 (by omega) hGrowP
      have pl0 : carry P 0 = 0 := rfl
      rw [hPU 0 (by omega),p0,pl0,Nat.sub_zero] at he
      simpa [extended,hGrowP] using he
    obtain ⟨ul1,tl1,rl1⟩ := one_head_low_carries U L hU hT (by omega) u0 hcU hcT
    have bad : EighteenNextRows 3 (T U L 31) (R U L 31) (Q U L 31) 0 0 0 := by
      have hind : L - 32 = 1 := congrArg (fun n : Nat => n - 32) l33
      simpa only [u3,hind,ul1,tl1,rl1] using rows
    exact False.elim (eighteen_three_all_zero_impossible _ _ _ bad)
  · exact interior

#print axioms same_u26_nine_one_nine_has_next_room
end P196.Research.NormalSixteenTerminalRoom
