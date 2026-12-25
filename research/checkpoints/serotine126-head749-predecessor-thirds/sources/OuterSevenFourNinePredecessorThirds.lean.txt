import P196.Actual196NongrowthAdjacency.OuterSevenFourThirdSupport

namespace P196.Actual196NongrowthAdjacency.OuterSevenFourNinePredecessorThirds

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
open OverflowCarryNormalization CarryHistory
open P196.Actual196NongrowthAdjacency.OuterSevenFourThirdSupport
open P196.Actual196NongrowthAdjacency.OuterThreeTwelvePriorClockMatrix
open P196.Actual196NongrowthAdjacency.Head117FourthIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
The existing head74 supplier and head312 matrix identify the same three
predecessors. Requiring the terminal third coefficient to be nine further
correlates their third coefficients and the actual high carry cuts.
No first-hit branch, original196 membership, or incoming width is assumed.
-/

private theorem eighteen_second_cut_zero
    (b : Nat) (hb : b ≤ 1)
    (he : 18 = 9 + (9 + b) % 10) : b = 0 := by
  have hbits : b = 0 ∨ b = 1 := by omega
  rcases hbits with hzero | hone
  · exact hzero
  · rw [hone] at he
    change (18 : Nat) = 9 at he
    omega

private theorem last_third_nine
    (y c z e : Nat) (hc : c ≤ 1)
    (hg : z = (y + 1) % 10 + (18 + c) % 10)
    (hcut : (z + e) / 10 = 0)
    (he : 9 = (z + 1) % 10 + (z + e) % 10) :
    z = 9 ∧ e = 0 := by
  have hmod : (18 + c) % 10 = 8 + c := by
    have hbits : c = 0 ∨ c = 1 := by omega
    rcases hbits with rfl | rfl <;> rfl
  rw [hmod] at hg
  have hsmall : z + e < 10 := by omega
  have hlower : 8 ≤ z := by omega
  by_cases hz : z = 9
  · exact ⟨hz, by omega⟩
  · have hlow : z + 1 < 10 := by omega
    rw [Nat.mod_eq_of_lt hlow, Nat.mod_eq_of_lt hsmall] at he
    omega

private theorem growing_nine_inverse
    (y b : Nat) (hy : y ≤ 18) (hb : b ≤ 1)
    (he : 9 = (y + 1) % 10 + (18 + (y + b) / 10) % 10) :
    (y = 0 ∧ (y + b) / 10 = 0) ∨
      (y = 9 ∧ b = 1 ∧ (y + b) / 10 = 1) := by
  by_cases hbelow : y < 9
  · have hsmall : y + b < 10 := by omega
    have hlow : y + 1 < 10 := by omega
    rw [Nat.div_eq_of_lt hsmall, Nat.mod_eq_of_lt hlow] at he
    change 9 = y + 1 + 8 at he
    exact Or.inl ⟨by omega, Nat.div_eq_of_lt hsmall⟩
  · by_cases heq : y = 9
    · subst y
      have hbits : b = 0 ∨ b = 1 := by omega
      rcases hbits with hzero | hone
      · rw [hzero] at he
        change (9 : Nat) = 8 at he
        omega
      · exact Or.inr ⟨rfl, hone, by rw [hone]; rfl⟩
    · have hlower : 10 ≤ y := by omega
      have hquot : (y + b) / 10 = 1 := by omega
      have hlowquot : (y + 1) / 10 = 1 := by omega
      have hmod := Nat.mod_add_div (y + 1) 10
      rw [hlowquot] at hmod
      rw [hquot] at he
      change 9 = (y + 1) % 10 + 9 at he
      omega

private theorem initial_third_profile
    (x a y : Nat) (ha : a ≤ 1)
    (hcut : (x + a) / 10 = 0)
    (he : y = x % 10 + (x + a) % 10) :
    (y = 0 → x = 0 ∧ a = 0) ∧
      (y = 9 → x = 4 ∧ a = 1) := by
  have hsmall : x + a < 10 := by omega
  have hxsmall : x < 10 := by omega
  rw [Nat.mod_eq_of_lt hxsmall, Nat.mod_eq_of_lt hsmall] at he
  constructor
  · intro hy
    omega
  · intro hy
    omega

/-- The predecessor thirds of a three-step head (7,4,9) have two correlated
profiles. Every displayed cut is taken on the same supplied iterPairs row.
The hypotheses contain no initial-width or first-hit assumption. -/
theorem three_step_head749_predecessor_thirds
    (s : Nat → Nat) (L : Nat) (ha : Admissible L s)
    (h0 : (iterPairs s L 3).2 0 = 7)
    (h1 : (iterPairs s L 3).2 1 = 4)
    (h2 : (iterPairs s L 3).2 2 = 9) :
    (iterPairs s L 2).2 2 = 9 ∧
      carry (iterPairs s L 2).2 ((iterPairs s L 2).1 - 3) = 0 ∧
      ((s 2 = 0 ∧ (iterPairs s L 1).2 2 = 0 ∧
        carry s (L - 3) = 0 ∧
        carry (iterPairs s L 1).2 ((iterPairs s L 1).1 - 2) = 0) ∨
       (s 2 = 4 ∧ (iterPairs s L 1).2 2 = 9 ∧
        carry s (L - 3) = 1 ∧
        carry (iterPairs s L 1).2 ((iterPairs s L 1).1 - 2) = 1 ∧
        carry (iterPairs s L 1).2 ((iterPairs s L 1).1 - 3) = 1)) := by
  let V := iterPairs s L 1
  let R := iterPairs s L 2
  let Q := iterPairs s L 3
  have haV : Admissible V.1 V.2 := iterPairs_admissible s L 1 ha
  have haR : Admissible R.1 R.2 := iterPairs_admissible s L 2 ha
  have hQ5 : 5 ≤ Q.1 := (three_step_head74_third_support s L ha h0 h1).1
  have hnext0 : nextColumns R.2 R.1 0 = 7 := h0
  have hnext1 : nextColumns R.2 R.1 1 = 4 := h1
  have hnextW : 3 ≤ nextWidth R.2 R.1 :=
    Nat.le_trans (by decide : 3 ≤ 5) hQ5
  have hboundary := head117_fourth_incoming_boundary R.2 R.1 haR hnextW
    (Or.inr (Or.inl ⟨hnext0, hnext1⟩))
  rcases hboundary with hbad | h74 | hbad
  · have hfalse : (7 : Nat) = 1 := hnext0.symm.trans hbad.1.1
    cases hfalse
  · rcases h74 with ⟨_, hcR, hR0, hR1, hRcut2, _⟩
    have hmatrix := two_step_head312_clock_matrix s L ha hR0 hR1
    change Head312ClockMatrix s V.2 R.2 L V.1 R.1 at hmatrix
    rcases hmatrix with
      ⟨hL4, hR5, hVL, _, hcS, hcV, hS0, hS1, hV0, hV1, _, _⟩
    have hV4 : 4 ≤ V.1 := by
      rw [hVL]
      exact hL4
    have hSi1 : 1 < L := Nat.lt_of_lt_of_le (by decide : 1 < 4) hL4
    have hSi2 : 2 < L := Nat.lt_of_lt_of_le (by decide : 2 < 4) hL4
    have hVi1 : 1 < V.1 := Nat.lt_of_lt_of_le (by decide : 1 < 4) hV4
    have hVi2 : 2 < V.1 := Nat.lt_of_lt_of_le (by decide : 2 < 4) hV4
    have hRi2 : 2 < R.1 := Nat.lt_of_lt_of_le (by decide : 2 < 5) hR5
    have hSlow1 : carry s 1 = 0 := by
      simp [carry, hS0]
    have hSlow2 : carry s 2 = 0 := by
      simp [carry, hS0, hS1]
    have hScut2bound :=
      carry_bounded s L ha.2.2.1 (L - 2) (Nat.sub_le L 2)
    have hSemit1 := folded_emission_no_overflow s L 1 hSi1 ha.2.2.2.1 hcS
    rw [show L - 1 - 1 = L - 2 by omega, hSlow1, hS1] at hSemit1
    change V.2 1 = 9 + (9 + carry s (L - 2)) % 10 at hSemit1
    rw [hV1] at hSemit1
    have hScut2 : carry s (L - 2) = 0 :=
      eighteen_second_cut_zero (carry s (L - 2)) hScut2bound hSemit1
    have hShigh := (folded_carry_transition s L 2 hSi2 ha.2.2.2.1).2
    rw [show L - 1 - 2 = L - 3 by omega, hScut2] at hShigh
    have hSemit2 := folded_emission_no_overflow s L 2 hSi2 ha.2.2.2.1 hcS
    rw [show L - 1 - 2 = L - 3 by omega, hSlow2] at hSemit2
    change V.2 2 = s 2 % 10 + (s 2 + carry s (L - 3)) % 10 at hSemit2
    have hScut3bound :=
      carry_bounded s L ha.2.2.1 (L - 3) (Nat.sub_le L 3)
    have hVlow2 : carry V.2 2 = 1 := by
      simp [carry, hV0, hV1]
    have hVcut2bound :=
      carry_bounded V.2 V.1 haV.2.2.1 (V.1 - 2) (Nat.sub_le V.1 2)
    have hVcut3bound :=
      carry_bounded V.2 V.1 haV.2.2.1 (V.1 - 3) (Nat.sub_le V.1 3)
    have hVhigh :=
      (folded_carry_transition V.2 V.1 2 hVi2 haV.2.2.2.1).2
    rw [show V.1 - 1 - 2 = V.1 - 3 by omega] at hVhigh
    have hVdelay := folded_delay_update V.2 V.1 1 hVi1 haV.2.2.2.1
    rw [show V.1 - 1 - 1 = V.1 - 2 by omega] at hVdelay
    have hVemit := folded_emission_overflow V.2 V.1 2 hVi2 hcV
    rw [hVdelay, hVlow2, hV1] at hVemit
    change R.2 2 =
      (V.2 2 + 1) % 10 + (18 + carry V.2 (V.1 - 2)) % 10 at hVemit
    have hRhigh := (folded_carry_transition R.2 R.1 2 hRi2 haR.2.2.2.1).2
    rw [show R.1 - 1 - 2 = R.1 - 3 by omega, hRcut2] at hRhigh
    have hRlow2 : carry R.2 2 = 1 := by
      simp [carry, hR0, hR1]
    have hRemit := folded_emission_no_overflow R.2 R.1 2 hRi2 haR.2.2.2.1 hcR
    rw [show R.1 - 1 - 2 = R.1 - 3 by omega, hRlow2] at hRemit
    change Q.2 2 =
      (R.2 2 + 1) % 10 + (R.2 2 + carry R.2 (R.1 - 3)) % 10 at hRemit
    have hQ2 : Q.2 2 = 9 := h2
    have hlast := last_third_nine
      (V.2 2) (carry V.2 (V.1 - 2)) (R.2 2) (carry R.2 (R.1 - 3))
      hVcut2bound hVemit hRhigh.symm (hQ2.symm.trans hRemit)
    rw [hlast.1, hVhigh] at hVemit
    have hVinverse := growing_nine_inverse
      (V.2 2) (carry V.2 (V.1 - 3))
      (haV.2.2.1 2 hVi2) hVcut3bound hVemit
    have hSprofile := initial_third_profile
      (s 2) (carry s (L - 3)) (V.2 2)
      hScut3bound hShigh.symm hSemit2
    rcases hVinverse with hzero | hnine
    · obtain ⟨hx, hcut⟩ := hSprofile.1 hzero.1
      exact ⟨hlast.1, hlast.2,
        Or.inl ⟨hx, hzero.1, hcut, hVhigh.trans hzero.2⟩⟩
    · obtain ⟨hx, hcut⟩ := hSprofile.2 hnine.1
      exact ⟨hlast.1, hlast.2,
        Or.inr ⟨hx, hnine.1, hcut, hVhigh.trans hnine.2.2, hnine.2.1⟩⟩
  · have hfalse : (4 : Nat) = 8 := hnext1.symm.trans hbad.1.2
    cases hfalse

#print axioms P196.Actual196NongrowthAdjacency.OuterSevenFourNinePredecessorThirds.three_step_head749_predecessor_thirds
end P196.Actual196NongrowthAdjacency.OuterSevenFourNinePredecessorThirds
