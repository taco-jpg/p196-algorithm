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
  omega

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

#print axioms seven_eight_source_entrance_support

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift
