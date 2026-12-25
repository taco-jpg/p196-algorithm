import P196.Actual196NongrowthAdjacency.ZeroFourPastFutureFourth
import P196.Actual196NongrowthAdjacency.ZeroFourImmediatePredecessor

/-! Source only; no compilation or replay is claimed.
The predecessor, successor width, three preceding nongrowth edges, and
zero-four future are one literal nextColumns history throughout.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroFourWithPredecessor

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem next_width_ge_four (P : Nat → Nat) (K : Nat) (hK : 4 ≤ K) :
    4 ≤ nextWidth P K := by
  unfold nextWidth
  split <;> omega

private theorem fifth_index_facts (K : Nat) (hK : 5 ≤ K) :
    3 < K ∧ 4 < K ∧ K-1-3 = K-4 ∧ K-1-4 = K-5 := by
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem predecessor_width_ge_five
    (P : Nat → Nat) (K : Nat) (hP : Admissible K P) (hK : 4 ≤ K)
    (p0 : P 0 = 10) (p3 : P 3 = 9) :
    5 ≤ K := by
  have hc : K = 4 ∨ 5 ≤ K := by omega
  rcases hc with h4 | h5
  · have hi : 0 < K := by omega
    have hs := hP.2.2.2.1 0 hi
    have h03 : P 0 = P 3 := by simpa only [h4] using hs
    rw [p0, p3] at h03
    omega
  · exact h5

private theorem third_low_carry (b : Nat) (hb : b = 6 ∨ b = 15) :
    (13+(b+1)/10)/10 = 1 := by
  rcases hb with h6 | h15
  · rw [h6]
  · rw [h15]

private theorem tail_digit_lower (d v : Nat) (h : v = d%10+9) :
    9 ≤ v := by omega

private theorem nine_at_zero_carry (x c : Nat)
    (hx : 9 ≤ x) (h : (x+c)/10 = 0) :
    x = 9 ∧ c = 0 := by
  constructor <;> omega

private theorem eighteen_carry_not_zero (c : Nat)
    (h : (18+c)/10 = 0) : False := by omega

private theorem fourth_at_most_three (x : Nat) (hx : x ∈ [1,2,3]) :
    x ≤ 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h1 | h2 | h3 <;> omega


private theorem successor_fourth_lower
    (P : Nat → Nat) (K : Nat) (hP : Admissible K P) (hK : 5 ≤ K)
    (hg : carry P K = 1) (p0 : P 0 = 10)
    (p1 : P 1 = 6 ∨ P 1 = 15) (p2 : P 2 = 13) (p3 : P 3 = 9)
    (hHigh : carry P (K-4) = 0) :
    9 ≤ nextColumns P K 4 := by
  obtain ⟨hi3, hi4, hr3, _⟩ := fifth_index_facts K hK
  have low1 : carry P 1 = 1 := by
    change (P 0+0)/10 = 1
    rw [p0]
  have low2 : carry P 2 = (P 1+1)/10 := by
    change (P 1+carry P 1)/10 = (P 1+1)/10
    rw [low1]
  have low3 : carry P 3 = 1 := by
    change (P 2+carry P 2)/10 = 1
    rw [p2, low2]
    exact third_low_carry (P 1) p1
  have low4 : carry P 4 = 1 := by
    change (P 3+carry P 3)/10 = 1
    rw [p3, low3]
  have delay3 := folded_delay_update P K 3 hi3 hP.2.2.2.1
  rw [hr3, p3, hHigh] at delay3
  change extended P K (K-4) = 9 at delay3
  have emit4 := folded_emission_overflow P K 4 hi4 hg
  rw [low4, delay3] at emit4
  exact tail_digit_lower (P 4+1) (nextColumns P K 4) emit4

private theorem zero_high_fourth_impossible
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 5 ≤ L)
    (hcU : carry U L = 0)
    (u0 : U 0 = 1) (u1 : U 1 = 7) (u2 : U 2 = 10) (u3 : U 3 = 3)
    (hLower : 9 ≤ U 4)
    (hUhigh4 : carry U (L-4) = 0)
    (hThigh4 : carry (T U L) (L-4) = 0) : False := by
  obtain ⟨_, hi4, _, hr4⟩ := fifth_index_facts L hL
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hUc := (folded_carry_transition U L 4 hi4 hU.2.2.2.1).2
  rw [hr4, hUhigh4] at hUc
  obtain ⟨u4, hUhigh5⟩ :=
    nine_at_zero_carry (U 4) (carry U (L-5)) hLower hUc.symm
  have low1 : carry U 1 = 0 := by
    change (U 0+0)/10 = 0
    rw [u0]
  have low2 : carry U 2 = 0 := by
    change (U 1+carry U 1)/10 = 0
    rw [u1, low1]
  have low3 : carry U 3 = 1 := by
    change (U 2+carry U 2)/10 = 1
    rw [u2, low2]
  have low4 : carry U 4 = 0 := by
    change (U 3+carry U 3)/10 = 0
    rw [u3, low3]
  have emit4 := folded_emission_no_overflow U L 4 hi4 hU.2.2.2.1 hcU
  rw [hr4, u4, low4, hUhigh5] at emit4
  change T U L 4 = 18 at emit4
  have hTc := (folded_carry_transition (T U L) L 4 hi4 hT.2.2.2.1).2
  rw [hr4, hThigh4, emit4] at hTc
  exact eighteen_carry_not_zero (carry (T U L) (L-5)) hTc.symm


/-- A literal predecessor fixes the zero-four fourth tuple to (3,14,1,1,0).
Both the successor and its width are defined from P, never independently
supplied as a row or a horizon. -/
theorem same_history_with_predecessor
    (P : Nat → Nat) (K : Nat) (hP : Admissible K P) (hK : 4 ≤ K) :
    let U := nextColumns P K
    let L := nextWidth P K
    carry U L = 0 →
    carry (T U L) L = 0 →
    carry (R U L) L = 0 →
    Q U L 0 = 11 →
    U 1 = 7 →
    (U 2 = 10 ∨ U 2 = 11) →
    Q U L 1 = 0 →
    Q U L 2 = 4 →
    carry (Q U L) L = 1 →
    carry (nextColumns (Q U L) L) (L+1) = 0 →
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) = 0 →
    nextColumns (nextColumns (nextColumns (Q U L) L) (L+1)) (L+1) 2 ≤ 9 →
    carry P K = 1 ∧ P 0 = 10 ∧ (P 1 = 6 ∨ P 1 = 15) ∧
    P 2 = 13 ∧ P 3 = 9 ∧ carry P (K-4) = 0 ∧
    (U 3,Q U L 3,carry U (L-4),carry (T U L) (L-4),carry (R U L) (L-4))
      = (3,14,1,1,0) := by
  dsimp only
  intro hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  let U := nextColumns P K
  let L := nextWidth P K
  have hUd : Admissible L U :=
    NormalizationBridge.admissible_next P K hP
  have hL4 : 4 ≤ L := next_width_ge_four P K hK
  have hL3 : 3 ≤ L := Nat.le_trans (by decide : 3 ≤ 4) hL4
  have hU0 : U 0 = 1 := (outer_chain U L hUd hL3 hcU hcT hcR hQ0).1
  obtain ⟨hUtwo10, _, _, _, _, _, hUthreeMem, hcases⟩ :=
    ZeroFourPastFutureFourth.same_word_past_future_fourth U L hUd hL4
      hcU hcT hcR hQ0 hUone hUtwo hQone hQtwo hgQ hA hB hS2
  have hUthreeSmall := fourth_at_most_three (U 3) hUthreeMem
  obtain ⟨hg, hUthree, p0, p1, p2, p3, hPhigh4⟩ :=
    ZeroFourImmediatePredecessor.actual_predecessor_fourth_three P K hP hK
      hU0 hUone hUtwo10 hUthreeSmall
  have hK5 := predecessor_width_ge_five P K hP hK p0 p3
  have hWidth : L = K+1 := by
    simp only [L, nextWidth, hg, Nat.one_ne_zero, if_false]
  have hL5 : 5 ≤ L := by
    rw [hWidth]
    exact Nat.le_trans hK5 (Nat.le_succ K)
  have hLower : 9 ≤ U 4 :=
    successor_fourth_lower P K hP hK5 hg p0 p1 p2 p3 hPhigh4
  have hexclude := zero_high_fourth_impossible U L hUd hL5 hcU
    hU0 hUone hUtwo10 hUthree hLower
  have hfinal :
      (U 3,Q U L 3,carry U (L-4),carry (T U L) (L-4),carry (R U L) (L-4))
        = (3,14,1,1,0) := by
    rcases hcases with hcase | hcase | hcase | hcase
    · have hhead : U 3 = 1 := congrArg Prod.fst hcase
      have hbad : (3 : Nat) = 1 := hUthree.symm.trans hhead
      cases hbad
    · have hhead : U 3 = 2 := congrArg Prod.fst hcase
      have hbad : (3 : Nat) = 2 := hUthree.symm.trans hhead
      cases hbad
    · have hparts :
          U 3 = 3 ∧ Q U L 3 = 9 ∧ carry U (L-4) = 0 ∧
          carry (T U L) (L-4) = 0 ∧ carry (R U L) (L-4) = 1 := by
        simpa only [Prod.mk.injEq] using hcase
      exact False.elim (hexclude hparts.2.2.1 hparts.2.2.2.1)
    · exact hcase
  exact ⟨hg, p0, p1, p2, p3, hPhigh4, hfinal⟩

#print axioms same_history_with_predecessor

end P196.Actual196NongrowthAdjacency.ZeroFourWithPredecessor
