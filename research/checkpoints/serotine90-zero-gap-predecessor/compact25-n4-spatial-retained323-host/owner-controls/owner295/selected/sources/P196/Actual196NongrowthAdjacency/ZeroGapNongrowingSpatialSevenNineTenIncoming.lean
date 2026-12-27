import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
This is a SAME-SPATIAL-index nongrowing predecessor classification.
The three output columns7,9,10 permit six profiles, not four: middle9 is
possible in the equal initial-cut states00 and11. No new caller restriction
removes these two silent-nine branches. All coefficient and carry arrays
belong to the same admissible finite row. No occurrence or exclusion claim.
The private balance helper is a literal source copy from source6a15.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNongrowingSpatialSevenNineTenIncoming

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem same_nongrowing_cell_balance
    (u : Nat → Nat) (U i : Nat) (hu : Admissible U u)
    (hi : i < U) (hNG : carry u U = 0) :
    carry u (i+1) = (u i + carry u i) / 10 ∧
    carry u (U-i) = (u i + carry u (U-(i+1))) / 10 ∧
    nextColumns u U i + 10 * (carry u (i+1) + carry u (U-i)) =
      2 * u i + carry u i + carry u (U-(i+1)) := by
  have hIndex : U-1-i = U-(i+1) := by omega
  obtain ⟨hLow, hHigh⟩ :=
    folded_carry_transition u U i hi hu.2.2.2.1
  have hEmit := next_column_no_overflow u U i hi hu.2.2.2.1 hNG
  rw [hIndex] at hHigh hEmit
  exact ⟨hLow, hHigh, hEmit⟩

private theorem seven_column
    (x low inner lowNext back : Nat)
    (hx : x≤18) (hLow : low≤1) (hInner : inner≤1)
    (hLowDiv : lowNext=(x+low)/10) (hBackDiv : back=(x+inner)/10)
    (hOutput : 7+10*(lowNext+back)=2*x+low+inner) :
    low+inner=1 ∧ lowNext=back ∧ x=3+10*back := by
  have hOpposite : low+inner=1 := by omega
  by_cases hSmall : x≤8
  · have hLowZero : (x+low)/10=0 := Nat.div_eq_of_lt (by omega)
    have hBackZero : (x+inner)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hLowZero] at hLowDiv
    rw [hBackZero] at hBackDiv
    exact ⟨hOpposite,by omega,by omega⟩
  · have hCases : x=9 ∨ 10≤x := by omega
    rcases hCases with hNine | hLarge
    · rw [hNine] at hLowDiv hBackDiv hOutput
      have hLowAt : lowNext=low := by omega
      have hBackAt : back=inner := by omega
      omega
    · have hLowOne : (x+low)/10=1 := by omega
      have hBackOne : (x+inner)/10=1 := by omega
      rw [hLowOne] at hLowDiv
      rw [hBackOne] at hBackDiv
      exact ⟨hOpposite,by omega,by omega⟩

private theorem nine_column
    (x low inner lowNext back : Nat)
    (hx : x≤18) (hLow : low≤1) (hInner : inner≤1)
    (hLowDiv : lowNext=(x+low)/10) (hBackDiv : back=(x+inner)/10)
    (hOutput : 9+10*(lowNext+back)=2*x+low+inner) :
    low+inner=1 ∧
      ((x=4+10*back ∧ lowNext=back) ∨
       (x=9 ∧ lowNext=low ∧ back=inner)) := by
  have hOpposite : low+inner=1 := by omega
  refine ⟨hOpposite,?_⟩
  by_cases hSmall : x≤8
  · have hLowZero : (x+low)/10=0 := Nat.div_eq_of_lt (by omega)
    have hBackZero : (x+inner)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hLowZero] at hLowDiv
    rw [hBackZero] at hBackDiv
    exact Or.inl ⟨by omega,by omega⟩
  · have hCases : x=9 ∨ 10≤x := by omega
    rcases hCases with hNine | hLarge
    · rw [hNine] at hLowDiv hBackDiv
      exact Or.inr ⟨hNine,by omega,by omega⟩
    · have hLowOne : (x+low)/10=1 := by omega
      have hBackOne : (x+inner)/10=1 := by omega
      rw [hLowOne] at hLowDiv
      rw [hBackOne] at hBackDiv
      exact Or.inl ⟨by omega,by omega⟩

private theorem ten_column
    (x low inner lowNext back : Nat)
    (hLow : low≤1) (hInner : inner≤1)
    (hLowDiv : lowNext=(x+low)/10) (hBackDiv : back=(x+inner)/10)
    (hOutput : 10+10*(lowNext+back)=2*x+low+inner) :
    inner=low ∧ lowNext=back ∧ x+low=5+10*back := by
  have hEqual : inner=low := by omega
  have hCarry : lowNext=back := by
    rw [hEqual] at hBackDiv
    exact hLowDiv.trans hBackDiv.symm
  exact ⟨hEqual,hCarry,by omega⟩

private theorem six_rows_from_cell_profiles
    (x0 x1 x2 l0 l1 l2 l3 b0 b1 b2 b3 : Nat)
    (hB0Bound : b0≤1)
    (hSeven : l0+b1=1 ∧ l1=b0 ∧ x0=3+10*b0)
    (hNine : l1+b2=1 ∧
      ((x1=4+10*b1 ∧ l2=b1) ∨ (x1=9 ∧ l2=l1 ∧ b1=b2)))
    (hTen : b3=l2 ∧ l3=b2 ∧ x2+l2=5+10*b2) :
    ([x0,x1,x2] = [3,9,15] ∧
      [l0,l1,l2,l3] = [0,0,0,1] ∧
      [b0,b1,b2,b3] =
        [0,1,1,0]) ∨
    ([x0,x1,x2] = [3,14,14] ∧
      [l0,l1,l2,l3] = [0,0,1,1] ∧
      [b0,b1,b2,b3] =
        [0,1,1,1]) ∨
    ([x0,x1,x2] = [13,14,4] ∧
      [l0,l1,l2,l3] = [0,1,1,0] ∧
      [b0,b1,b2,b3] =
        [1,1,0,1]) ∨
    ([x0,x1,x2] = [3,4,15] ∧
      [l0,l1,l2,l3] = [1,0,0,1] ∧
      [b0,b1,b2,b3] =
        [0,0,1,0]) ∨
    ([x0,x1,x2] = [13,4,5] ∧
      [l0,l1,l2,l3] = [1,1,0,0] ∧
      [b0,b1,b2,b3] =
        [1,0,0,0]) ∨
    ([x0,x1,x2] = [13,9,4] ∧
      [l0,l1,l2,l3] = [1,1,1,0] ∧
      [b0,b1,b2,b3] =
        [1,0,0,1]) := by
  rcases hSeven with ⟨hSevenOpposite,hSevenCarry,hSevenValue⟩
  rcases hNine with ⟨hNineOpposite,hNineCases⟩
  rcases hTen with ⟨hTenEqual,hTenCarry,hTenValue⟩
  have hB0Cases : b0=0 ∨ b0=1 := by omega
  rcases hNineCases with ⟨hNineValue,hNineCarry⟩ | ⟨hNineValue,hNineCarry,hNineBack⟩
  · have hB1Cases : b1=0 ∨ b1=1 := by omega
    rcases hB0Cases with hB0Zero | hB0One
    · rcases hB1Cases with hB1Zero | hB1One
      · have hState : x0 = 3 ∧ x1 = 4 ∧ x2 = 15 ∧ l0 = 1 ∧ l1 = 0 ∧ l2 = 0 ∧ l3 = 1 ∧ b2 = 1 ∧ b3 = 0 := by omega
        obtain ⟨hX0,hX1,hX2,hL0,hL1,hL2,hL3,hB2,hB3⟩ := hState
        exact Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [hX0,hX1,hX2],
          by simp only [hL0,hL1,hL2,hL3],
          by simp only [hB0Zero,hB1Zero,hB2,hB3]⟩))))
      · have hState : x0 = 3 ∧ x1 = 14 ∧ x2 = 14 ∧ l0 = 0 ∧ l1 = 0 ∧ l2 = 1 ∧ l3 = 1 ∧ b2 = 1 ∧ b3 = 1 := by omega
        obtain ⟨hX0,hX1,hX2,hL0,hL1,hL2,hL3,hB2,hB3⟩ := hState
        exact Or.inr (Or.inl (⟨by simp only [hX0,hX1,hX2],
          by simp only [hL0,hL1,hL2,hL3],
          by simp only [hB0Zero,hB1One,hB2,hB3]⟩))
    · rcases hB1Cases with hB1Zero | hB1One
      · have hState : x0 = 13 ∧ x1 = 4 ∧ x2 = 5 ∧ l0 = 1 ∧ l1 = 1 ∧ l2 = 0 ∧ l3 = 0 ∧ b2 = 0 ∧ b3 = 0 := by omega
        obtain ⟨hX0,hX1,hX2,hL0,hL1,hL2,hL3,hB2,hB3⟩ := hState
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by simp only [hX0,hX1,hX2],
          by simp only [hL0,hL1,hL2,hL3],
          by simp only [hB0One,hB1Zero,hB2,hB3]⟩)))))
      · have hState : x0 = 13 ∧ x1 = 14 ∧ x2 = 4 ∧ l0 = 0 ∧ l1 = 1 ∧ l2 = 1 ∧ l3 = 0 ∧ b2 = 0 ∧ b3 = 1 := by omega
        obtain ⟨hX0,hX1,hX2,hL0,hL1,hL2,hL3,hB2,hB3⟩ := hState
        exact Or.inr (Or.inr (Or.inl (⟨by simp only [hX0,hX1,hX2],
          by simp only [hL0,hL1,hL2,hL3],
          by simp only [hB0One,hB1One,hB2,hB3]⟩)))
  · rcases hB0Cases with hB0Zero | hB0One
    · have hState : x0 = 3 ∧ x2 = 15 ∧ l0 = 0 ∧ l1 = 0 ∧ l2 = 0 ∧ l3 = 1 ∧ b1 = 1 ∧ b2 = 1 ∧ b3 = 0 := by omega
      obtain ⟨hX0,hX2,hL0,hL1,hL2,hL3,hB1,hB2,hB3⟩ := hState
      exact Or.inl (⟨by simp only [hX0,hNineValue,hX2],
        by simp only [hL0,hL1,hL2,hL3],
        by simp only [hB0Zero,hB1,hB2,hB3]⟩)
    · have hState : x0 = 13 ∧ x2 = 4 ∧ l0 = 1 ∧ l1 = 1 ∧ l2 = 1 ∧ l3 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 1 := by omega
      obtain ⟨hX0,hX2,hL0,hL1,hL2,hL3,hB1,hB2,hB3⟩ := hState
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by simp only [hX0,hNineValue,hX2],
        by simp only [hL0,hL1,hL2,hL3],
        by simp only [hB0One,hB1,hB2,hB3]⟩)))))


theorem nongrowing_spatial_seven_nine_ten_predecessors
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hi : i+2 < L)
    (hNG : carry q L = 0)
    (h0 : nextColumns q L i = 7)
    (h1 : nextColumns q L (i+1) = 9)
    (h2 : nextColumns q L (i+2) = 10) :
    ([q i,q (i+1),q (i+2)] = [3,9,15] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [0,0,0,1] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [0,1,1,0]) ∨
    ([q i,q (i+1),q (i+2)] = [3,14,14] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [0,0,1,1] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [0,1,1,1]) ∨
    ([q i,q (i+1),q (i+2)] = [13,14,4] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [0,1,1,0] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [1,1,0,1]) ∨
    ([q i,q (i+1),q (i+2)] = [3,4,15] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [1,0,0,1] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [0,0,1,0]) ∨
    ([q i,q (i+1),q (i+2)] = [13,4,5] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [1,1,0,0] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [1,0,0,0]) ∨
    ([q i,q (i+1),q (i+2)] = [13,9,4] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [1,1,1,0] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [1,0,0,1]) := by
  have bQ0 := hq.2.2.1 i (by omega)
  have bQ1 := hq.2.2.1 (i+1) (by omega)
  have bL0 := carry_bounded q L hq.2.2.1 i (by omega)
  have bH0 := carry_bounded q L hq.2.2.1 (L-i) (Nat.sub_le L i)
  have bL1 := carry_bounded q L hq.2.2.1 (i+1) (by omega)
  have bH1 := carry_bounded q L hq.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have bL2 := carry_bounded q L hq.2.2.1 (i+2) (by omega)
  have bH2 := carry_bounded q L hq.2.2.1 (L-(i+2)) (Nat.sub_le L (i+2))
  have bH3 := carry_bounded q L hq.2.2.1 (L-(i+3)) (Nat.sub_le L (i+3))
  obtain ⟨hLow1,hHigh0,hEmit0⟩ :=
    same_nongrowing_cell_balance q L i hq (by omega) hNG
  change carry q (i+1) = (q i + carry q i) / 10 at hLow1
  change carry q (L-i) = (q i + carry q (L-(i+1))) / 10 at hHigh0
  change nextColumns q L i + 10 * (carry q (i+1) + carry q (L-i)) =
    2 * q i + carry q i + carry q (L-(i+1)) at hEmit0
  rw [h0] at hEmit0
  obtain ⟨hLow2,hHigh1,hEmit1⟩ :=
    same_nongrowing_cell_balance q L (i+1) hq (by omega) hNG
  change carry q (i+2) = (q (i+1) + carry q (i+1)) / 10 at hLow2
  change carry q (L-(i+1)) = (q (i+1) + carry q (L-(i+2))) / 10 at hHigh1
  change nextColumns q L (i+1) + 10 * (carry q (i+2) + carry q (L-(i+1))) =
    2 * q (i+1) + carry q (i+1) + carry q (L-(i+2)) at hEmit1
  rw [h1] at hEmit1
  obtain ⟨hLow3,hHigh2,hEmit2⟩ :=
    same_nongrowing_cell_balance q L (i+2) hq (by omega) hNG
  change carry q (i+3) = (q (i+2) + carry q (i+2)) / 10 at hLow3
  change carry q (L-(i+2)) = (q (i+2) + carry q (L-(i+3))) / 10 at hHigh2
  change nextColumns q L (i+2) + 10 * (carry q (i+3) + carry q (L-(i+2))) =
    2 * q (i+2) + carry q (i+2) + carry q (L-(i+3)) at hEmit2
  rw [h2] at hEmit2
  have hAtSeven := seven_column (q i) (carry q i) (carry q (L-(i+1)))
    (carry q (i+1)) (carry q (L-i)) bQ0 bL0 bH1 hLow1 hHigh0 hEmit0
  have hAtNine := nine_column (q (i+1)) (carry q (i+1)) (carry q (L-(i+2)))
    (carry q (i+2)) (carry q (L-(i+1))) bQ1 bL1 bH2 hLow2 hHigh1 hEmit1
  have hAtTen := ten_column (q (i+2)) (carry q (i+2)) (carry q (L-(i+3)))
    (carry q (i+3)) (carry q (L-(i+2))) bL2 bH3 hLow3 hHigh2 hEmit2
  exact six_rows_from_cell_profiles
    (q i) (q (i+1)) (q (i+2))
    (carry q i) (carry q (i+1)) (carry q (i+2)) (carry q (i+3))
    (carry q (L-i)) (carry q (L-(i+1))) (carry q (L-(i+2))) (carry q (L-(i+3)))
    bH0 hAtSeven hAtNine hAtTen

#print axioms nongrowing_spatial_seven_nine_ten_predecessors

end P196.Actual196NongrowthAdjacency.ZeroGapNongrowingSpatialSevenNineTenIncoming
