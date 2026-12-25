import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNextNine

/-!
Correlated original-source neighbours at the first following nine in the
source-four / next-seven-or-eight family. Every scalar port in the physical
application is an actual carry of the same q/g/e history.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift

open DecimalDigits FoldedDecimal
open ZeroGapSevenEightNextNine ZeroGapFourMarkerNextSevenEight

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- F is the preceding second-growth coefficient. A/B and G/V are the
two neighbouring original-source and first-growth coefficients.
p,t,r,D,R retain their actual source/growth carry correlations. -/
def SourceEntranceSupport (F A B G V p t r D R : Nat) : Prop :=
  t = r ∧ D = R ∧
  ((F = 7 ∧ A = 7+9*p ∧ (A = 7 ∨ A = 16) ∧ G = 11 ∧
      V = 7+9*D ∧ B = 9*(D+t) ∧ (B = 0 ∨ B = 9 ∨ B = 18) ∧
      (B = 9 → t = p ∧ D+p = 1)) ∨
   (F = 8 ∧ A = 8+9*p ∧ (A = 8 ∨ A = 17) ∧ G = 12 ∧
      V = 15 ∧ D = 1 ∧ B = 7+9*t ∧ (B = 7 ∨ B = 16)))

private theorem first_source_column
    (A G p r : Nat)
    (hA : A = 5 ∨ A = 7 ∨ A = 8 ∨ A = 14 ∨ A = 16 ∨ A = 17)
    (hr : r ≤ 1) (hp : p = A/10)
    (hG : G+10*p = A+4+(A+r)/10) :
    p = (A+r)/10 ∧
    (((A = 5 ∨ A = 14) ∧ G = 9) ∨
     ((A = 7 ∨ A = 16) ∧ G = 11) ∨
     ((A = 8 ∨ A = 17) ∧ G = 12)) := by
  rcases hA with h5 | h7 | h8 | h14 | h16 | h17 <;> omega

private theorem first_growth_columns
    (F G R : Nat) (hF : F = 7 ∨ F = 8)
    (hG : G = 9 ∨ G = 11 ∨ G = 12) (hR : R ≤ 1)
    (he : F+10*((G+1)/10) = G+5+(G+R)/10) :
    (G+1)/10 = 1 ∧ (G+R)/10 = 1 ∧
      ((F = 7 ∧ G = 11) ∨ (F = 8 ∧ G = 12)) := by
  rcases hG with h9 | h11 | h12 <;> omega

private theorem first_source_shape
    (F A G p : Nat) (hp : p = A/10)
    (hA : ((A = 5 ∨ A = 14) ∧ G = 9) ∨
      ((A = 7 ∨ A = 16) ∧ G = 11) ∨
      ((A = 8 ∨ A = 17) ∧ G = 12))
    (hF : (F = 7 ∧ G = 11) ∨ (F = 8 ∧ G = 12)) :
    A = F+9*p ∧ G = F+4 ∧
      (F = 7 → A = 7 ∨ A = 16) ∧
      (F = 8 → A = 8 ∨ A = 17) := by
  omega

private theorem source_emission_reduce (V B F p r t : Nat)
    (he : V+10*(t+p) = B+(F+9*p)+p+r) :
    V+10*t = B+F+r := by
  omega

private theorem second_nine_reduce (V G F D R : Nat) (hG : G = F+4)
    (he : 9+10*(D+1) = V+G+1+R) :
    V+F+R = 14+10*D := by
  omega

private theorem growth_ne_nine (F V D R : Nat)
    (hF : F = 7 ∨ F = 8) (hR : R ≤ 1)
    (he : V+F+R = 14+10*D) : V ≠ 9 := by
  omega

private theorem quotient_equal_of_non_nine (B a b : Nat)
    (hB : B ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hne : B ≠ 9) :
    (B+a)/10 = (B+b)/10 := by
  by_cases heq : (B+a)/10 = (B+b)/10
  · exact heq
  · exact False.elim (hne
      ((IncomingCarry.column_transfer_ne_iff B a b hB ha hb).mp heq).2)

private theorem growth_balance_reduce (V F D R : Nat)
    (he : V+F+R = 14+10*D) (hmatch : D = R) :
    V+F = 14+9*D := by
  omega

private theorem nine_carry_bit (p t : Nat) (hp : p ≤ 1)
    (ht : t = (9+p)/10) : t = p := by
  omega

private theorem source_nine_constraints (F V D p r t : Nat)
    (hF : F = 7 ∨ F = 8) (hD : D ≤ 1) (hr : r ≤ 1) (ht : t ≤ 1)
    (hV : V+F = 14+9*D) (he : V+10*t = 9+F+r)
    (htp : t = p) :
    F = 7 ∧ t = r ∧ t = p ∧ D+p = 1 := by
  have hDcases : D = 0 ∨ D = 1 := by omega
  rcases hDcases with hD0 | hD1 <;> omega

private theorem source_balance_reduce (V B F t r : Nat)
    (he : V+10*t = B+F+r) (hmatch : t = r) :
    V+9*t = B+F := by
  omega

private theorem seven_growth_value (V D : Nat)
    (he : V+7 = 14+9*D) : V = 7+9*D := by
  omega

private theorem seven_source_value (B V D t : Nat)
    (hV : V = 7+9*D) (he : V+9*t = B+7) :
    B = 9*(D+t) := by
  omega

private theorem seven_source_set (B D t : Nat)
    (hD : D ≤ 1) (ht : t ≤ 1) (hB : B = 9*(D+t)) :
    B = 0 ∨ B = 9 ∨ B = 18 := by
  omega

private theorem eight_source_solution (B V p t D : Nat)
    (hp : p ≤ 1) (ht : t ≤ 1) (hD : D ≤ 1)
    (hV : V+8 = 14+9*D) (he : V+9*t = B+8)
    (hquot : t = (B+p)/10) :
    V = 15 ∧ D = 1 ∧ B = 7+9*t ∧ (B = 7 ∨ B = 16) := by
  omega

/-- Narrow two-growth entrance support. The existing non-nine carry
reset is applied to the actual quotient pairs; the source-nine case
retains its distinct incoming bit and both correlated outgoing ports. -/
theorem seven_eight_source_entrance_support
    (F A B G V p r s t R S D : Nat)
    (hF : F = 7 ∨ F = 8)
    (hA : A = 5 ∨ A = 7 ∨ A = 8 ∨ A = 14 ∨ A = 16 ∨ A = 17)
    (hB : B ≤ 18) (hV : V ≤ 18)
    (hp : p ≤ 1) (hr : r ≤ 1) (hs : s ≤ 1) (ht : t ≤ 1)
    (hR : R ≤ 1) (hS : S ≤ 1) (hD : D ≤ 1)
    (hpEq : p = A/10)
    (htEq : t = (B+p)/10) (hrEq : r = (B+s)/10)
    (hDEq : D = (V+(G+1)/10)/10) (hREq : R = (V+S)/10)
    (hG : G+10*p = A+4+(A+r)/10)
    (hE : F+10*((G+1)/10) = G+5+(G+R)/10)
    (hVeq : V+10*(t+(A+r)/10) = B+A+p+r)
    (hNine : 9+10*(D+(G+R)/10) = V+G+(G+1)/10+R) :
    SourceEntranceSupport F A B G V p t r D R := by
  obtain ⟨hsourceHigh, hsourceCases⟩ :=
    first_source_column A G p r hA hr hpEq hG
  have hGset : G = 9 ∨ G = 11 ∨ G = 12 := by
    rcases hsourceCases with h9 | h11 | h12
    · exact Or.inl h9.2
    · exact Or.inr (Or.inl h11.2)
    · exact Or.inr (Or.inr h12.2)
  obtain ⟨hc1, hb1, hgrowthCases⟩ := first_growth_columns F G R hF hGset hR hE
  obtain ⟨hAform, hGform, hAseven, hAeight⟩ :=
    first_source_shape F A G p hpEq hsourceCases hgrowthCases
  have sourceLinear : V+10*t = B+F+r := by
    have he := hVeq
    rw [← hsourceHigh] at he
    rw [hAform] at he
    exact source_emission_reduce V B F p r t he
  have growthLinear : V+F+R = 14+10*D :=
    second_nine_reduce V G F D R hGform
      (by simpa only [hc1, hb1] using hNine)
  have hVnine : V ≠ 9 := growth_ne_nine F V D R hF hR growthLinear
  have hDlow : D = (V+1)/10 := by simpa only [hc1] using hDEq
  have hDmatch : D = R :=
    hDlow.trans ((quotient_equal_of_non_nine V 1 S hV
      (by decide : (1 : Nat) ≤ 1) hS hVnine).trans hREq.symm)
  have growthBalance : V+F = 14+9*D :=
    growth_balance_reduce V F D R growthLinear hDmatch
  have sourceNine : B = 9 → F = 7 ∧ t = r ∧ t = p ∧ D+p = 1 := by
    intro hB9
    have htp : t = p :=
      nine_carry_bit p t hp (by simpa only [hB9] using htEq)
    exact source_nine_constraints F V D p r t hF hD hr ht growthBalance
      (by simpa only [hB9] using sourceLinear) htp
  have htmatch : t = r := by
    by_cases hB9 : B = 9
    · exact (sourceNine hB9).2.1
    · exact htEq.trans
        ((quotient_equal_of_non_nine B p s hB hp hs hB9).trans hrEq.symm)
  have sourceBalance : V+9*t = B+F :=
    source_balance_reduce V B F t r sourceLinear htmatch
  dsimp only [SourceEntranceSupport]
  refine ⟨htmatch, hDmatch, ?_⟩
  rcases hF with hseven | height
  · have hVV : V = 7+9*D :=
      seven_growth_value V D (by simpa only [hseven] using growthBalance)
    have hBB : B = 9*(D+t) :=
      seven_source_value B V D t hVV
        (by simpa only [hseven] using sourceBalance)
    refine Or.inl ⟨hseven, ?_, hAseven hseven, ?_, hVV, hBB,
      seven_source_set B D t hD ht hBB, ?_⟩
    · simpa only [hseven] using hAform
    · simpa only [hseven] using hGform
    · intro hB9
      exact ⟨(sourceNine hB9).2.2.1, (sourceNine hB9).2.2.2⟩
  · obtain ⟨hVV, hDD, hBB, hBset⟩ :=
      eight_source_solution B V p t D hp ht hD
        (by simpa only [height] using growthBalance)
        (by simpa only [height] using sourceBalance) htEq
    refine Or.inr ⟨height, ?_, hAeight height, ?_, hVV, hDD, hBB, hBset⟩
    · simpa only [height] using hAform
    · simpa only [height] using hGform

private theorem source_positions (L W j : Nat)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hW : W = L+1) :
    4 ≤ j ∧ 5 ≤ j ∧ j+1 < L ∧ j+2 < L ∧ j+3 ≤ L ∧
      j+1 < W ∧ j+2 < W ∧ j+3 ≤ W := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem outer_first_index (L j : Nat) (hi : j+1 < L) :
    L-(j+1)+1 = L-j := by omega

private theorem outer_second_index (L j : Nat) (hi : j+2 < L) :
    L-(j+2)+1 = L-(j+1) := by omega

private theorem previous_one (j : Nat) : j+1-1 = j := by omega
private theorem previous_two (j : Nat) : j+2-1 = j+1 := by omega

private theorem reflected_one (L j : Nat) :
    L-1-(j+1) = L-(j+2) := by omega

private theorem reflected_two (L j : Nat) :
    L-1-(j+2) = L-(j+3) := by omega

private theorem growth_first_emission_reduce (F G c b : Nat)
    (he : F+10*(c+1) = G+14+1+b) :
    F+10*c = G+5+b := by omega

/-- Preserve all accepted8597 source-history facts and append the
correlated original-source/first-growth entrance support at the same cut. -/
theorem physical_four_marker_seven_eight_source_entrance
    (q : Nat → Nat) (L j : Nat) (ha : Admissible L q)
    (h0 : q 0 = 9) (h1 : q 1 = 9) (h2 : q 2 = 10) (h3 : q 3 = 9)
    (hj0 : 6 ≤ j) (hj : j < L-4) (hx : q j ≤ 8)
    (hpre : ∀ i, 4 ≤ i → i < j → q i = 9)
    (hfour : q j = 4) :
    let g := nextColumns q L
    let W := nextWidth q L
    let e := nextColumns g W
    let N := nextWidth g W
    carry e N = 0 →
    carry (nextColumns e N) N = 0 →
    carry (nextColumns (nextColumns e N) N) N = 0 →
    (∀ i, i < N → nextColumns (nextColumns (nextColumns e N) N) N i ≤ 9) →
    (e (j+1) = 7 ∨ e (j+1) = 8) →
    e (j+2) = 9 →
    carry q L = 1 ∧ W = L+1 ∧ carry g W = 1 ∧ N = L+2 ∧
    NextSevenEightSupport (e (j+1))
      (carry e (j+2))
      (carry (nextColumns e N) (j+2))
      (carry (nextColumns (nextColumns e N) N) (j+2))
      (carry e (N-(j+2)))
      (carry (nextColumns e N) (N-(j+2)))
      (carry (nextColumns (nextColumns e N) N) (N-(j+2)))
      (nextColumns e N (j+1))
      (nextColumns (nextColumns e N) N (j+1))
      (nextColumns (nextColumns (nextColumns e N) N) N (j+1)) ∧
    NextNineTransfer e N (j+2) ∧
    carry (nextColumns (nextColumns e N) N) (j+2) = 1 ∧
    (carry (nextColumns e N) (N-(j+2)) = 1 → e (j+1) = 7) ∧
    SourceEntranceSupport (e (j+1)) (q (j+1)) (q (j+2))
      (g (j+1)) (g (j+2))
      (carry q (j+2)) (carry q (j+3)) (carry q (L-(j+2)))
      (carry g (j+3)) (carry g (W-(j+2))) := by
  dsimp only
  let g := nextColumns q L
  let W := nextWidth q L
  let e := nextColumns g W
  let N := nextWidth g W
  let h := nextColumns e N
  let k := nextColumns h N
  let m := nextColumns k N
  change carry e N = 0 → carry h N = 0 → carry k N = 0 →
    (∀ i, i < N → m i ≤ 9) → (e (j+1) = 7 ∨ e (j+1) = 8) →
    e (j+2) = 9 → _
  intro hc0 hc1 hc2 hsmall hE78 hnine
  obtain ⟨hcq, hW, hcg, hN, hsOld, hfirst, hk1, htransient⟩ :=
    physical_four_marker_seven_eight_next_nine
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hfour
      hc0 hc1 hc2 hsmall hE78 hnine
  change W = L+1 at hW
  change carry g W = 1 at hcg
  change N = L+2 at hN
  obtain ⟨hj4, hj5, hiQ1, hiQ2, hiQ3, hiG1, hiG2, hiG3⟩ :=
    source_positions L W j hj0 hj hW
  have haG : Admissible W g := NormalizationBridge.admissible_next q L ha
  have neighbours :=
    ZeroGapMarkerNeighbourRestrictions.physical_nonempty_marker_neighbour_restrictions
      q L j ha h0 h1 h2 h3 hj0 hj hx hpre hc0 hc1 hc2 hsmall
  have hAset :
      q (j+1) = 5 ∨ q (j+1) = 7 ∨ q (j+1) = 8 ∨
      q (j+1) = 14 ∨ q (j+1) = 16 ∨ q (j+1) = 17 := by
    rcases neighbours with hfourCase | hsevenCase
    · exact hfourCase.2.1
    · exact False.elim ((by decide : ¬ (4 : Nat) = 7)
        (hfour.symm.trans hsevenCase.1))
  obtain ⟨_, _, qp, _, _, gp, _⟩ :=
    ZeroGapMarkerSecondGrowth.first_marker_two_step_output
      q L j ha h0 h1 h2 h3 hj5 hj hx hpre
  change (∀ i, 4 ≤ i → i ≤ j →
    carry q i = 1 ∧ carry q (L-i) = 0) at qp
  change (∀ i, 4 ≤ i → i ≤ j →
    carry g i = 0 ∧ carry g (W-i) = 1) at gp
  obtain ⟨_, _, hgj⟩ := ZeroGapMarkerOutput.first_marker_output_strip
    q L j ha h0 h1 h2 h3 hj4 hj hx hpre
  change g j = q j+10 at hgj
  have hgj14 : g j = 14 := by simpa only [hfour] using hgj
  have qloj : carry q j = 1 := (qp j hj4 (Nat.le_refl j)).1
  have qhij : carry q (L-j) = 0 := (qp j hj4 (Nat.le_refl j)).2
  have gloj : carry g j = 0 := (gp j hj4 (Nat.le_refl j)).1
  have ghij : carry g (W-j) = 1 := (gp j hj4 (Nat.le_refl j)).2
  have qlo1 : carry q (j+1) = 0 := by
    change (q j+carry q j)/10 = 0
    simpa only [hfour, qloj] using (show (4+1)/10 = (0 : Nat) by decide)
  have glo1 : carry g (j+1) = 1 := by
    change (g j+carry g j)/10 = 1
    simpa only [hgj14, gloj] using (show (14+0)/10 = (1 : Nat) by decide)
  let F := e (j+1)
  let A := q (j+1)
  let B := q (j+2)
  let G := g (j+1)
  let V := g (j+2)
  let p := carry q (j+2)
  let r := carry q (L-(j+2))
  let s := carry q (L-(j+3))
  let t := carry q (j+3)
  let R := carry g (W-(j+2))
  let S := carry g (W-(j+3))
  let D := carry g (j+3)
  have qb := carry_bounded q L ha.2.2.1
  have gb := carry_bounded g W haG.2.2.1
  have hpEq : p = A/10 := by
    change (q (j+1)+carry q (j+1))/10 = q (j+1)/10
    rw [qlo1, Nat.add_zero]
  have htEq : t = (B+p)/10 := by rfl
  have qbackA : carry q (L-(j+1)) = (A+r)/10 := by
    change carry q (L-(j+1)) =
      (q (j+1)+carry q (L-(j+2)))/10
    simpa only [reflected_one L j] using
      (folded_carry_transition q L (j+1) hiQ1 ha.2.2.2.1).2
  have hrEq : r = (B+s)/10 := by
    change carry q (L-(j+2)) =
      (q (j+2)+carry q (L-(j+3)))/10
    simpa only [reflected_two L j] using
      (folded_carry_transition q L (j+2) hiQ2 ha.2.2.2.1).2
  have glo2 : carry g (j+2) = (G+1)/10 := by
    change (G+carry g (j+1))/10 = (G+1)/10
    rw [glo1]
  have hDEq : D = (V+(G+1)/10)/10 := by
    change (V+carry g (j+2))/10 = (V+(G+1)/10)/10
    rw [glo2]
  have gbackG : carry g (W-(j+1)) = (G+R)/10 := by
    change carry g (W-(j+1)) =
      (g (j+1)+carry g (W-(j+2)))/10
    simpa only [reflected_one W j] using
      (folded_carry_transition g W (j+1) hiG1 haG.2.2.2.1).2
  have hREq : R = (V+S)/10 := by
    change carry g (W-(j+2)) =
      (g (j+2)+carry g (W-(j+3)))/10
    simpa only [reflected_two W j] using
      (folded_carry_transition g W (j+2) hiG2 haG.2.2.2.1).2
  have eqG : G+10*p = A+4+(A+r)/10 := by
    have he := next_column_overflow_interior q L (j+1)
      (Nat.succ_pos j) hiQ1 ha.2.2.2.1 hcq
    change G+10*(p+carry q (L-(j+1)+1)) =
      A+q (j+1-1)+carry q (j+1)+carry q (L-(j+1)) at he
    rw [outer_first_index L j hiQ1, previous_one j, hfour, qlo1, qhij, qbackA] at he
    simpa only [Nat.add_zero] using he
  have eqE : F+10*((G+1)/10) = G+5+(G+R)/10 := by
    have he := next_column_overflow_interior g W (j+1)
      (Nat.succ_pos j) hiG1 haG.2.2.2.1 hcg
    change F+10*(carry g (j+2)+carry g (W-(j+1)+1)) =
      G+g (j+1-1)+carry g (j+1)+carry g (W-(j+1)) at he
    rw [outer_first_index W j hiG1, previous_one j, hgj14,
      glo1, ghij, glo2, gbackG] at he
    exact growth_first_emission_reduce F G ((G+1)/10) ((G+R)/10) he
  have eqV : V+10*(t+(A+r)/10) = B+A+p+r := by
    have he := next_column_overflow_interior q L (j+2)
      (Nat.succ_pos (j+1)) hiQ2 ha.2.2.2.1 hcq
    change V+10*(t+carry q (L-(j+2)+1)) =
      B+q (j+2-1)+p+r at he
    rw [outer_second_index L j hiQ2, previous_two j, qbackA] at he
    exact he
  have eqNine : 9+10*(D+(G+R)/10) = V+G+(G+1)/10+R := by
    have he := next_column_overflow_interior g W (j+2)
      (Nat.succ_pos (j+1)) hiG2 haG.2.2.2.1 hcg
    change e (j+2)+10*(D+carry g (W-(j+2)+1)) =
      V+g (j+2-1)+carry g (j+2)+R at he
    rw [hnine, outer_second_index W j hiG2, previous_two j, glo2, gbackG] at he
    exact he
  have hsupport : SourceEntranceSupport F A B G V p t r D R :=
    seven_eight_source_entrance_support F A B G V p r s t R S D
      hE78 hAset (ha.2.2.1 (j+2) hiQ2) (haG.2.2.1 (j+2) hiG2)
      (qb (j+2) (Nat.le_of_lt hiQ2))
      (qb (L-(j+2)) (Nat.sub_le _ _))
      (qb (L-(j+3)) (Nat.sub_le _ _)) (qb (j+3) hiQ3)
      (gb (W-(j+2)) (Nat.sub_le _ _))
      (gb (W-(j+3)) (Nat.sub_le _ _)) (gb (j+3) hiG3)
      hpEq htEq hrEq hDEq hREq eqG eqE eqV eqNine
  exact ⟨hcq, hW, hcg, hN, hsOld, hfirst, hk1, htransient, hsupport⟩

#print axioms seven_eight_source_entrance_support
#print axioms physical_four_marker_seven_eight_source_entrance

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift
