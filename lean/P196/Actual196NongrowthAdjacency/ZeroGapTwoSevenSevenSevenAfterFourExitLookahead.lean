import P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit

/-!
SOURCE_ONLY_NATIVE_PENDING.

One further actual column after either output-nine case of AfterFourExit.
All cases keep the SAME three rows, complete finite joins and actual cuts.
The old exit's reflected carry is not an additional premise.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExitLookahead

open DecimalDigits FoldedDecimal
open ZeroGapTwoSevenSevenSevenAfterFourExit

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- A necessary coefficient/port profile at one actual column.
The outgoing reflected q carry remains its actual bounded bit. -/
def LookaheadCell (q r p : Nat → Nat) (L W V k : Nat)
    (x B P ql rl rh pl ph : Nat) : Prop :=
  q k = x ∧ r k = B ∧ p k = P ∧
    carry q (k+1) = ql ∧ carry q (L-(k+1)) ≤ 1 ∧
    carry r (k+1) = rl ∧ carry r (W-(k+1)) = rh ∧
    carry p (k+1) = pl ∧ carry p (V-(k+1)) = ph

def AfterFourExitLookaheadCases
    (q r p : Nat → Nat) (L W V i : Nat) : Prop :=
  let k := i+1
  (r i = 11 ∧
    ((nextColumns p V k = 9 ∧
        LookaheadCell q r p L W V k
          (4+9*carry q (L-k)) 11 4 (carry q (L-k)) 1 1 0 1) ∨
     (nextColumns p V k = 4 ∧
        LookaheadCell q r p L W V k
          (3+9*carry q (L-k)) 10 2 (carry q (L-k)) 1 1 0 0))) ∨
  (r i = 14 ∧
    ((nextColumns p V k = 9 ∧
       (LookaheadCell q r p L W V k 11 1 4 1 0 1 0 0 ∨
        LookaheadCell q r p L W V k 14 4 9 1 0 0 1 0 ∨
        (LookaheadCell q r p L W V k 9 9 9 0 1 0 1 0 ∧
          carry q (L-(k+1)) = 1))) ∨
     (nextColumns p V k = 4 ∧
        LookaheadCell q r p L W V k 10 0 1 1 0 0 0 1)))

private theorem low_zero_terminal
    (P v Y : Nat) (hv : v ≤ 1)
    (hc : 0 = (P+v)/10)
    (he : Y = P%10+(P+v)%10)
    (hY : Y = 9 ∨ Y = 4) :
    (Y = 9 ∧ P = 4 ∧ v = 1) ∨ (Y = 4 ∧ P = 2 ∧ v = 0) := by
  have hPv : P+v < 10 := by omega
  have hP : P < 10 := by omega
  rw [Nat.mod_eq_of_lt hP, Nat.mod_eq_of_lt hPv] at he
  rcases hY with h9 | h4
  · exact Or.inl ⟨h9, by omega, by omega⟩
  · exact Or.inr ⟨h4, by omega, by omega⟩

private theorem high_one_even
    (B u k : Nat) (hB : B ≤ 18) (hu : u ≤ 1)
    (hc : 1 = (B+u)/10)
    (he : 2*k = (B+1)%10+(B+u)%10) :
    B = 9+k ∧ u = 1 := by
  have hucases : u = 0 ∨ u = 1 := by omega
  rcases hucases with hu0 | hu1
  · subst hu0
    simp only [Nat.add_zero] at hc he
    omega
  · subst hu1
    constructor
    · omega
    · rfl

private theorem selected_left_growth
    (x a z t k : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hz : z ≤ 1) (ht : t ≤ 1)
    (hk0 : 1 ≤ k) (hk1 : k ≤ 8)
    (hq : z = (x+t)/10)
    (he : (x+a)%10+(7+9*a+z)%10 = k+7) :
    x = k+9*z ∧ (x+a)/10 = z := by
  have hacases : a = 0 ∨ a = 1 := by omega
  have hzcases : z = 0 ∨ z = 1 := by omega
  rcases hacases with ha0 | ha1
  · subst ha0
    rcases hzcases with hz0 | hz1
    · subst hz0
      constructor <;> omega
    · subst hz1
      constructor <;> omega
  · subst ha1
    rcases hzcases with hz0 | hz1
    · subst hz0
      constructor <;> omega
    · subst hz1
      constructor <;> omega

private theorem after_left_scalar
    (x a z t u v B P Y : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hz : z ≤ 1) (ht : t ≤ 1)
    (hu : u ≤ 1) (hv : v ≤ 1) (hBbound : B ≤ 18)
    (hq : z = (x+t)/10)
    (hB : B = (x+a)%10+(7+9*a+z)%10)
    (hr : 1 = (B+u)/10)
    (hP : P = (B+1)%10+(B+u)%10)
    (hp : 0 = (P+v)/10)
    (he : Y = P%10+(P+v)%10)
    (hY : Y = 9 ∨ Y = 4) :
    (Y = 9 ∧ x = 4+9*z ∧ B = 11 ∧ P = 4 ∧
      u = 1 ∧ v = 1 ∧ (x+a)/10 = z) ∨
    (Y = 4 ∧ x = 3+9*z ∧ B = 10 ∧ P = 2 ∧
      u = 1 ∧ v = 0 ∧ (x+a)/10 = z) := by
  rcases low_zero_terminal P v Y hv hp he hY with
    ⟨hY9, hP4, hv1⟩ | ⟨hY4, hP2, hv0⟩
  · obtain ⟨hB11, hu1⟩ := high_one_even B u 2 hBbound hu hr
      (by simpa only [hP4] using hP)
    obtain ⟨hx4, hdiv⟩ := selected_left_growth x a z t 4 hx ha hz ht
      (by decide) (by decide) hq
      (by simpa only [hB11] using hB.symm)
    exact Or.inl ⟨hY9, hx4, hB11, hP4, hu1, hv1, hdiv⟩
  · obtain ⟨hB10, hu1⟩ := high_one_even B u 1 hBbound hu hr
      (by simpa only [hP2] using hP)
    obtain ⟨hx3, hdiv⟩ := selected_left_growth x a z t 3 hx ha hz ht
      (by decide) (by decide) hq
      (by simpa only [hB10] using hB.symm)
    exact Or.inr ⟨hY4, hx3, hB10, hP2, hu1, hv0, hdiv⟩

private theorem after_right_scalar
    (x t u v B P Y : Nat)
    (hx : x ≤ 18) (ht : t ≤ 1) (hu : u ≤ 1) (hv : v ≤ 1)
    (hq : 1 = (x+t)/10)
    (hB : B = x%10)
    (hr : 0 = (B+u)/10)
    (hP : P = (B+1)%10+(B+u)%10)
    (hp : 0 = (P+v)/10)
    (he : Y = (P+1)%10+(P+v)%10)
    (hY : Y = 9 ∨ Y = 4) :
    (Y = 9 ∧
      ((x = 11 ∧ B = 1 ∧ P = 4 ∧ u = 1 ∧ v = 0 ∧ x/10 = 1) ∨
       (x = 14 ∧ B = 4 ∧ P = 9 ∧ u = 0 ∧ v = 0 ∧ x/10 = 1) ∨
       (x = 9 ∧ B = 9 ∧ P = 9 ∧ t = 1 ∧
         u = 0 ∧ v = 0 ∧ x/10 = 0))) ∨
    (Y = 4 ∧ x = 10 ∧ B = 0 ∧ P = 1 ∧
      u = 0 ∧ v = 1 ∧ x/10 = 1) := by
  have hxlo : 9 ≤ x := by omega
  have hPv : P+v < 10 := by omega
  by_cases hx9 : x = 9
  · subst hx9
    have ht1 : t = 1 := by omega
    have hB9 : B = 9 := by simpa only using hB
    subst hB9
    have hu0 : u = 0 := by omega
    subst hu0
    have hP9 : P = 9 := by simpa only [Nat.add_zero] using hP
    subst hP9
    have hv0 : v = 0 := by omega
    subst hv0
    have hY9 : Y = 9 := by simpa only [Nat.add_zero] using he
    exact Or.inl ⟨hY9, Or.inr (Or.inr
      ⟨rfl, rfl, rfl, ht1, rfl, rfl, rfl⟩)⟩
  · have hx10 : 10 ≤ x := by omega
    have hBsmall : B ≤ 8 := by omega
    have hxlinear : x = B+10 := by omega
    have hB1 : B+1 < 10 := by omega
    have hBu : B+u < 10 := by omega
    have hPlinear : P = 2*B+1+u := by
      rw [Nat.mod_eq_of_lt hB1, Nat.mod_eq_of_lt hBu] at hP
      omega
    by_cases hP9 : P = 9
    · have hB4 : B = 4 := by omega
      have hu0 : u = 0 := by omega
      have hv0 : v = 0 := by omega
      have hx14 : x = 14 := by omega
      have hY9 : Y = 9 := by simpa only [hP9, hv0] using he
      refine Or.inl ⟨hY9, Or.inr (Or.inl
        ⟨hx14, hB4, hP9, hu0, hv0, ?_⟩)⟩
      rw [hx14] <;> decide
    · have hP1 : P+1 < 10 := by omega
      have hYlinear : Y = 2*P+1+v := by
        rw [Nat.mod_eq_of_lt hP1, Nat.mod_eq_of_lt hPv] at he
        omega
      rcases hY with hY9 | hY4
      · have hP4 : P = 4 := by omega
        have hv0 : v = 0 := by omega
        have hB1 : B = 1 := by omega
        have hu1 : u = 1 := by omega
        have hx11 : x = 11 := by omega
        refine Or.inl ⟨hY9, Or.inl
          ⟨hx11, hB1, hP4, hu1, hv0, ?_⟩⟩
        rw [hx11] <;> decide
      · have hP1 : P = 1 := by omega
        have hv1 : v = 1 := by omega
        have hB0 : B = 0 := by omega
        have hu0 : u = 0 := by omega
        have hx10 : x = 10 := by omega
        refine Or.inr ⟨hY4, hx10, hB0, hP1, hu0, hv1, ?_⟩
        rw [hx10] <;> decide

/-- Preserve the first output-nine classification, then classify one
further actual output nine or four at the SAME three-row interior column. -/
theorem growth_two_nongrowth_after_four_exit_lookahead
    (q r p : Nat → Nat) (L W V i : Nat)
    (hq : Admissible L q) (hr : Admissible W r) (hp : Admissible V p)
    (hi0 : 1 ≤ i) (hi : i < L)
    (hqG : carry q L = 1) (hrNG : carry r W = 0) (hpNG : carry p V = 0)
    (hW : nextWidth q L = W)
    (hqr : ∀ j, j < W → nextColumns q L j = r j)
    (hV : nextWidth r W = V)
    (hrp : ∀ j, j < V → nextColumns r W j = p j)
    (hprev : q (i-1) = 4)
    (hqPreviousLow : carry q (i-1) = 1)
    (hrLow : carry r i = 1) (hrHigh : carry r (W-i) = 1)
    (hpLow : carry p i = 1) (hpHigh : carry p (V-i) = 0)
    (hfirst : nextColumns p V i = 9)
    (hnexti : i+1 < L)
    (hnext : nextColumns p V (i+1) = 9 ∨ nextColumns p V (i+1) = 4) :
    carry q i = 0 ∧ nextColumns p V i = 9 ∧
      AfterFourExitNineCases q r p L W V i ∧
      AfterFourExitLookaheadCases q r p L W V i := by
  obtain ⟨hqi0, holdCases⟩ :=
    growth_two_nongrowth_after_four_exit_cases q r p L W V i
      hq hr hp hi0 hi hqG hrNG hpNG hW hqr hV hrp
      hprev hqPreviousLow hrLow hrHigh hpLow hpHigh (Or.inl hfirst)
  have hold : AfterFourExitNineCases q r p L W V i := by
    rcases holdCases with ⟨_, hold⟩ | ⟨hfour, _⟩
    · exact hold
    · have hbad : (9 : Nat) = 4 := hfirst.symm.trans hfour
      omega

  let k := i+1
  have hk : k < L := hnexti
  have hk0 : 1 ≤ k := by dsimp [k]; omega
  have hWeq : W = L+1 := by
    simpa [nextWidth, hqG] using hW.symm
  have hVeq : V = W := by
    simpa [nextWidth, hrNG] using hV.symm
  have hkr : k < W := by omega
  have hkp : k < V := by omega
  have hqi : L-1-k = L-(k+1) := by omega
  have hri : W-1-k = W-(k+1) := by omega
  have hpi : V-1-k = V-(k+1) := by omega
  have hsymidx : L-1-i = L-k := by dsimp [k]; omega
  have hsym : q (L-k) = q i := by
    rw [← hsymidx]
    exact (hq.2.2.2.1 i hi).symm
  have hdelayIndex : L-k < L := by omega
  have hqbound := carry_bounded q L hq.2.2.1
  have hrbound := carry_bounded r W hr.2.2.1
  have hpbound := carry_bounded p V hp.2.2.1
  have hA : carry q (L-i) ≤ 1 := hqbound _ (by omega)
  have hT : carry q (L-(k+1)) ≤ 1 := hqbound _ (by omega)
  have hU : carry r (W-(k+1)) ≤ 1 := hrbound _ (by omega)
  have hV : carry p (V-(k+1)) ≤ 1 := hpbound _ (by omega)

  have hqHighEq :
      carry q (L-k) = (q k+carry q (L-(k+1)))/10 := by
    simpa only [hqi] using
      (folded_carry_transition q L k hk hq.2.2.2.1).2
  have hB : r k =
      (q k+carry q k)%10+(q i+carry q (L-k))%10 := by
    have he := (hqr k hkr).symm.trans
      (folded_emission_overflow q L k hk hqG)
    simpa only [extended, if_pos hdelayIndex, output, hsym] using he
  have hrHighEq :
      carry r (W-k) = (r k+carry r (W-(k+1)))/10 := by
    simpa only [hri] using
      (folded_carry_transition r W k hkr hr.2.2.2.1).2
  have hP : p k =
      (r k+carry r k)%10+(r k+carry r (W-(k+1)))%10 := by
    have he := (hrp k hkp).symm.trans
      (folded_emission_no_overflow r W k hkr hr.2.2.2.1 hrNG)
    simpa only [hri] using he
  have hpHighEq :
      carry p (V-k) = (p k+carry p (V-(k+1)))/10 := by
    simpa only [hpi] using
      (folded_carry_transition p V k hkp hp.2.2.2.1).2
  have hOutput : nextColumns p V k =
      (p k+carry p k)%10+(p k+carry p (V-(k+1)))%10 := by
    simpa only [hpi] using
      folded_emission_no_overflow p V k hkp hp.2.2.2.1 hpNG
  have hqNext :
      carry q (k+1) = (q k+carry q k)/10 :=
    (folded_carry_transition q L k hk hq.2.2.2.1).1
  have hrNext :
      carry r (k+1) = (r k+carry r k)/10 :=
    (folded_carry_transition r W k hkr hr.2.2.2.1).1
  have hpNext :
      carry p (k+1) = (p k+carry p k)/10 :=
    (folded_carry_transition p V k hkp hp.2.2.2.1).1

  refine ⟨hqi0, hfirst, hold, ?_⟩
  dsimp only [AfterFourExitLookaheadCases]
  rcases hold with hleft | hright
  · rcases hleft with
      ⟨hQold, hRold, hPold, hqLow, hqHigh, hrL, hrH, hpL, hpH⟩
    have hqLowK : carry q k = carry q (L-i) := hqLow
    have hqHighK : carry q (L-k) ≤ 1 := hqHigh
    have hrLowK : carry r k = 1 := hrL
    have hrHighK : carry r (W-k) = 1 := hrH
    have hpLowK : carry p k = 0 := hpL
    have hpHighK : carry p (V-k) = 0 := hpH
    have hqNextA : carry q (k+1) = (q k+carry q (L-i))/10 := by
      simpa only [hqLowK] using hqNext
    have hs := after_left_scalar
      (q k) (carry q (L-i)) (carry q (L-k)) (carry q (L-(k+1)))
      (carry r (W-(k+1))) (carry p (V-(k+1))) (r k) (p k)
      (nextColumns p V k)
      (hq.2.2.1 k hk) hA hqHighK hT hU hV (hr.2.2.1 k hkr)
      hqHighEq
      (by simpa only [hqLowK, hQold] using hB)
      (by simpa only [hrHighK] using hrHighEq)
      (by simpa only [hrLowK] using hP)
      (by simpa only [hpHighK] using hpHighEq)
      (by simpa only [hpLowK, Nat.add_zero] using hOutput)
      hnext
    refine Or.inl ⟨hRold, ?_⟩
    rcases hs with
      ⟨hY9, hx4, hB11, hP4, hu1, hv1, hdiv⟩ |
      ⟨hY4, hx3, hB10, hP2, hu1, hv0, hdiv⟩
    · refine Or.inl ⟨hY9, ?_⟩
      refine ⟨hx4, hB11, hP4, hqNextA.trans hdiv, hT, ?_, hu1, ?_, hv1⟩
      · simpa only [hB11, hrLowK] using hrNext
      · simpa only [hP4, hpLowK] using hpNext
    · refine Or.inr ⟨hY4, ?_⟩
      refine ⟨hx3, hB10, hP2, hqNextA.trans hdiv, hT, ?_, hu1, ?_, hv0⟩
      · simpa only [hB10, hrLowK] using hrNext
      · simpa only [hP2, hpLowK] using hpNext
  · rcases hright with
      ⟨hQold, hRold, hPold, hqOldHigh, hqLow, hqHigh, hrL, hrH, hpL, hpH⟩
    have hqLowK : carry q k = 0 := hqLow
    have hqHighK : carry q (L-k) = 1 := hqHigh
    have hrLowK : carry r k = 1 := hrL
    have hrHighK : carry r (W-k) = 0 := hrH
    have hpLowK : carry p k = 1 := hpL
    have hpHighK : carry p (V-k) = 0 := hpH
    have hqNextB : carry q (k+1) = (q k)/10 := by
      simpa only [hqLowK, Nat.add_zero] using hqNext
    have hdelayZero : (9+1)%10 = 0 := by decide
    have hs := after_right_scalar
      (q k) (carry q (L-(k+1))) (carry r (W-(k+1)))
      (carry p (V-(k+1))) (r k) (p k) (nextColumns p V k)
      (hq.2.2.1 k hk) hT hU hV
      (by simpa only [hqHighK] using hqHighEq)
      (by simpa only [hqLowK, hQold, hqHighK, hdelayZero, Nat.add_zero] using hB)
      (by simpa only [hrHighK] using hrHighEq)
      (by simpa only [hrLowK] using hP)
      (by simpa only [hpHighK] using hpHighEq)
      (by simpa only [hpLowK] using hOutput)
      hnext
    refine Or.inr ⟨hRold, ?_⟩
    rcases hs with ⟨hY9, hnine⟩ |
      ⟨hY4, hx10, hB0, hP1, hu0, hv1, hdiv⟩
    · refine Or.inl ⟨hY9, ?_⟩
      rcases hnine with
        ⟨hx11, hB1, hP4, hu1, hv0, hdiv⟩ |
        ⟨hx14, hB4, hP9, hu0, hv0, hdiv⟩ |
        ⟨hx9, hB9, hP9, ht1, hu0, hv0, hdiv⟩
      · refine Or.inl ?_
        refine ⟨hx11, hB1, hP4, hqNextB.trans hdiv, hT, ?_, hu1, ?_, hv0⟩
        · simpa only [hB1, hrLowK] using hrNext
        · simpa only [hP4, hpLowK] using hpNext
      · refine Or.inr (Or.inl ?_)
        refine ⟨hx14, hB4, hP9, hqNextB.trans hdiv, hT, ?_, hu0, ?_, hv0⟩
        · simpa only [hB4, hrLowK] using hrNext
        · simpa only [hP9, hpLowK] using hpNext
      · refine Or.inr (Or.inr ⟨?_, ht1⟩)
        refine ⟨hx9, hB9, hP9, hqNextB.trans hdiv, hT, ?_, hu0, ?_, hv0⟩
        · simpa only [hB9, hrLowK] using hrNext
        · simpa only [hP9, hpLowK] using hpNext
    · refine Or.inr ⟨hY4, ?_⟩
      refine ⟨hx10, hB0, hP1, hqNextB.trans hdiv, hT, ?_, hu0, ?_, hv1⟩
      · simpa only [hB0, hrLowK] using hrNext
      · simpa only [hP1, hpLowK] using hpNext

#print axioms growth_two_nongrowth_after_four_exit_lookahead

end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExitLookahead
