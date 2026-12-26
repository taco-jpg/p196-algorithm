private theorem initial_successor_low_two
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hL : 6≤L) (hU0 : carry u L=0)
    (hFirst : u 0=1) (hSecond : u 1=7) :
    carry (nextColumns u L) 2=1 := by
  let T := nextColumns u L
  have hi : 1<L := by omega
  have hLowOne : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [hFirst]
  have hLowTwo : carry u 2=0 := by
    change (u 1+carry u 1)/10=0
    rw [hSecond,hLowOne]
  have hInner : carry u (L-2)≤1 :=
    carry_bounded u L hu.2.2.1 (L-2) (Nat.sub_le _ _)
  have hBackEq := reflected_carry u L 1 hu hi
  change carry u (L-1)=(u 1+carry u (L-2))/10 at hBackEq
  rw [hSecond] at hBackEq
  have hDiv : (7+carry u (L-2))/10=0 := by omega
  have hBack : carry u (L-1)=0 := hBackEq.trans hDiv
  have hColumn := nongrowth_equation u L 1 hu hi hU0
  change T 1+10*(carry u 2+carry u (L-1))=
    2*u 1+carry u 1+carry u (L-2) at hColumn
  rw [hLowTwo,hBack,hSecond,hLowOne] at hColumn
  have hWidth : nextWidth u L=L := by simp [nextWidth,hU0]
  have hT : Admissible L T := by
    simpa only [hWidth] using NormalizationBridge.admissible_next u L hu
  have hTLow : carry T 1≤1 :=
    carry_bounded T L hT.2.2.1 1 (Nat.le_of_lt hi)
  change (T 1+carry T 1)/10=1
  omega

theorem original_prefix_two_carry_guards
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hL : 6≤L) (hU0 : carry u L=0)
    (hFirst : u 0=1) (hSecond : u 1=7) :
    carry u 2=0 ∧ carry (nextColumns u L) 2=1 := by
  exact ⟨initial_low_two_zero u hFirst hSecond,
    initial_successor_low_two u L hu hL hU0 hFirst hSecond⟩

