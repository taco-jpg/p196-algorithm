import P196.Direct196Nongrowth.ThreeEntryElevenCountZeroSixteenTwoExcluded

/- SOURCE_ONLY_UNCOMPILED.
Shared actual-history supplier for the surviving K2 alpha0 head14 cases.
The original private small-even argument is extended to head14 and exposed
through a new public contract; its defining parent source is unchanged.
No original K2/K3 caller is weakened or claimed closed. The actual raw17
attachment remains a separate consumer obligation.
-/
namespace Direct196Nongrowth.ActualFourteenSevenSixteenAncestry

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory
open Direct196Nongrowth.ThreeEntryElevenCountZeroNinePredecessor
open Direct196Nongrowth.ThreeEntryElevenCountZeroSixteenTwoExcluded

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem actual_even_half_predecessor
    (s K n b : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=2*n)
    (second : columnSum v K 1=b)
    (modes : n=4 ∨ n=7 ∨ n=8) (small : n=4 → b<7) :
    ∃ w : Nat → Nat,
      Canonical (orbit 196 (s-1)) w K ∧ SameIncomingDigits w v K K ∧
      carry (columnSum w K) K=0 ∧ columnSum w K 0=n ∧
      carry (columnSum w K) 1=0 ∧ carry (columnSum w K) (K-1)=0 ∧
      carry (columnSum w K) 2=0 ∧
      b=2*columnSum w K 1+carry (columnSum w K) (K-2) := by
  obtain ⟨w,J,before⟩ := canonical_exists (orbit 196 (s-1))
    (orbit_positive 196 (by decide) (s-1))
  have stepEquation : step (orbit 196 (s-1))=orbit 196 s := by
    calc
      step (orbit 196 (s-1))=orbit 196 (s-1+1) := rfl
      _=orbit 196 s := by rw [show s-1+1=s by omega]
  have edge := canonical_step_digits
    (orbit 196 (s-1)) (orbit 196 s) J K w v before canonical stepEquation
  rcases edge.digits with ⟨flat,sameWidth,_digits⟩ |
    ⟨growing,grownWidth,digits⟩
  · subst J
    let q := columnSum w K
    have admissible : Admissible K q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have lowZero : carry q 0=0 := rfl
    have headCell := folded_carry_transition q K 0 (by omega)
      admissible.2.2.2.1
    have headOrdinary := headCell.1
    change carry q 1=q 0/10 at headOrdinary
    have headReflected := headCell.2
    simp only [Nat.sub_zero] at headReflected
    rw [flat] at headReflected
    have headBit := edge.carry_bounds (K-1) (by omega)
    have headMap : nextColumns q K 0=2*n :=
      (edge.columns 0 (by omega)).trans head
    have headEmission := next_column_no_overflow q K 0 (by omega)
      admissible.2.2.2.1 flat
    simp only [Nat.sub_zero] at headEmission
    rw [headMap,flat,lowZero] at headEmission
    have headHalf : q 0=n := by omega
    have lowOne : carry q 1=0 := by omega
    have highOne : carry q (K-1)=0 := by omega
    have secondCell := folded_carry_transition q K 1 (by omega)
      admissible.2.2.2.1
    have secondOrdinary := secondCell.1
    have secondReflected := secondCell.2
    rw [show K-1-1=K-2 by omega,highOne] at secondReflected
    have lowTwo : carry q 2=0 := by
      rw [lowOne] at secondOrdinary
      omega
    have secondMap : nextColumns q K 1=b :=
      (edge.columns 1 (by omega)).trans second
    have secondEmission := next_column_no_overflow q K 1 (by omega)
      admissible.2.2.2.1 flat
    rw [show K-1-1=K-2 by omega,secondMap,highOne,lowOne,lowTwo]
      at secondEmission
    exact ⟨w,before,edge,flat,headHalf,lowOne,highOne,lowTwo,by omega⟩
  · subst K
    let q := columnSum w J
    have admissible : Admissible J q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have positive : 0<J := before.1
    have firstRoom : 1<J := by omega
    have lastRoom : J-1<J := by omega
    have units := digits 0 (by omega)
    have leading := digits J (by omega)
    have actualOne : extended q J J=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    rw [actualOne] at leading
    have unitsOutput : output q 0=v 0 := by
      simpa only [extended,positive,if_true] using units
    change (q 0+0)%10=v 0 at unitsOutput
    have targetHead : v 0+v J=2*n := by
      simpa only [columnSum,reflected,Nat.add_sub_cancel,Nat.sub_zero] using head
    have headBound := admissible.2.2.1 0 positive
    have farBit := edge.carry_bounds (J-1) (by omega)
    have headReflected := (folded_carry_transition q J 0 positive
      admissible.2.2.2.1).2
    simp only [Nat.sub_zero] at headReflected
    rw [growing] at headReflected
    have smallHead : q 0=9+2*n ∧ n=4 := by
      rcases modes with four | seven | eight <;> omega
    have smallBound : b<7 := small smallHead.2
    have symmetry : q (J-1)=q 0 := by
      simpa only [show J-1-(J-1)=0 by omega] using
        admissible.2.2.2.1 (J-1) lastRoom
    have secondMap : nextColumns q J 1=b :=
      (edge.columns 1 (by omega)).trans second
    have secondEmission := folded_emission_overflow q J 1 firstRoom growing
    simp only [extended,if_pos lastRoom,output] at secondEmission
    rw [secondMap,symmetry,smallHead.1] at secondEmission
    omega

theorem actual_eight_second_ne_zero
    (s K : Nat) (v : Nat → Nat) (time : 3≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=8) :
    columnSum v K 1≠0 := by
  intro second
  obtain ⟨w,before,_edge,_flat,four,_lowOne,_farOne,_lowTwo,equation⟩ :=
    actual_even_half_predecessor s K 4 0 v (by omega) canonical room head second
      (Or.inl rfl) (by intro _; decide)
  have sourceSecond : columnSum w K 1=0 := by omega
  exact actual_four_second_ne_zero (s-1) K w (by omega)
    before room four sourceSecond

theorem actual_sixteen_second_ne_one
    (s K : Nat) (v : Nat → Nat) (time : 4≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 3≤K) (head : columnSum v K 0=16) :
    columnSum v K 1≠1 := by
  intro second
  obtain ⟨w,before,edge,_flat,eight,_lowOne,_farOne,_lowTwo,equation⟩ :=
    actual_even_half_predecessor s K 8 1 v (by omega) canonical room head second
      (Or.inr (Or.inr rfl)) (by intro impossible; omega)
  have farBound := edge.carry_bounds (K-2) (by omega)
  have sourceSecond : columnSum w K 1=0 := by omega
  exact actual_eight_second_ne_zero (s-1) K w (by omega)
    before room eight sourceSecond

private theorem canonical_seven_second_three_or_eight
    (n N J K b : Nat) (u v : Nat → Nat)
    (before : Canonical n u J) (after : Canonical N v K)
    (stepEquation : step n=N) (room : 4≤K)
    (head : columnSum v K 0=7) (second : columnSum v K 1=b)
    (choice : b=3 ∨ b=8) :
    SameIncomingDigits u v J K ∧ SevenImageModes J K u v ∧
    ((J=K ∧ carry (columnSum u J) J=0 ∧ columnSum u J 0=3 ∧
        ((b=3 ∧ columnSum u J 1=11) ∨ (b=8 ∧ columnSum u J 1=14))) ∨
     (J+1=K ∧ carry (columnSum u J) J=1 ∧ columnSum u J 0=16 ∧
        b=8 ∧ (columnSum u J 1=1 ∨ columnSum u J 1=10))) := by
  have whole := canonical_seven_image n N J K u v before after stepEquation head
  refine ⟨whole.1,whole.2,?_⟩
  have edge := whole.1
  rcases whole.2 with ⟨width,flat,three,farOne,_units,_leading⟩ |
    ⟨width,growing,sixteen,_units,_leading⟩
  · subst J
    let q := columnSum u K
    have ad : Admissible K q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have lowOne : carry q 1=0 := by
      change (q 0+0)/10=0
      rw [three]
      decide
    have cells := folded_carry_transition q K 1 (by omega) ad.2.2.2.1
    have ordinary := cells.1
    have reflected := cells.2
    rw [show K-1-1=K-2 by omega,farOne] at reflected
    rw [lowOne] at ordinary
    have farTwo := edge.carry_bounds (K-2) (by omega)
    have bound := ad.2.2.1 1 (by omega)
    have image : nextColumns q K 1=b :=
      (edge.columns 1 (by omega)).trans second
    have emission := next_column_no_overflow q K 1 (by omega) ad.2.2.2.1 flat
    rw [show K-1-1=K-2 by omega,image,farOne,lowOne] at emission
    have classified : (b=3 ∧ q 1=11) ∨ (b=8 ∧ q 1=14) := by
      rcases choice with small | large <;> omega
    exact Or.inl ⟨rfl,flat,three,classified⟩
  · subst K
    let q := columnSum u J
    have ad : Admissible J q :=
      NormalizationBridge.canonical_admissible _ _ _ before
    have lowOne : carry q 1=1 := by
      change (q 0+0)/10=1
      rw [sixteen]
      decide
    have reflected := (folded_carry_transition q J 1 (by omega)
      ad.2.2.2.1).2
    rw [show J-1-1=J-2 by omega] at reflected
    have farOne := edge.carry_bounds (J-1) (by omega)
    have farTwo := edge.carry_bounds (J-2) (by omega)
    have bound := ad.2.2.1 1 (by omega)
    have delay := folded_delay_update q J 0 (by omega) ad.2.2.2.1
    change extended q J (J-1)=(q 0+carry q (J-1))%10 at delay
    rw [sixteen] at delay
    have image : nextColumns q J 1=b :=
      (edge.columns 1 (by omega)).trans second
    have emission := folded_emission_overflow q J 1 (by omega) growing
    rw [image,lowOne,delay] at emission
    have classified : b=8 ∧ (q 1=1 ∨ q 1=10) := by
      rcases choice with small | large <;> omega
    exact Or.inr ⟨rfl,growing,sixteen,classified⟩

theorem actual_seven_three_previous
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 4≤K) (head : columnSum v K 0=7)
    (second : columnSum v K 1=3) :
    ∃ u : Nat → Nat,
      Canonical (orbit 196 (s-1)) u K ∧
      SameIncomingDigits u v K K ∧ SevenImageModes K K u v ∧
      carry (columnSum u K) K=0 ∧
      columnSum u K 0=3 ∧ columnSum u K 1=11 := by
  obtain ⟨u,J,before⟩ := canonical_exists (orbit 196 (s-1))
    (orbit_positive 196 (by decide) (s-1))
  have stepEquation : step (orbit 196 (s-1))=orbit 196 s := by
    change orbit 196 (s-1+1)=orbit 196 s
    rw [show s-1+1=s by omega]
  obtain ⟨edge,modes,classified⟩ := canonical_seven_second_three_or_eight
    (orbit 196 (s-1)) (orbit 196 s) J K 3 u v
    before canonical stepEquation room head second (Or.inl rfl)
  rcases classified with ⟨width,flat,three,values⟩ |
    ⟨_width,_growing,_sixteen,impossible,_values⟩
  · subst J
    have eleven : columnSum u K 1=11 := by
      rcases values with good | impossible <;> omega
    exact ⟨u,before,edge,modes,flat,three,eleven⟩
  · omega

theorem actual_seven_eight_previous
    (s K : Nat) (v : Nat → Nat) (time : 5≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 4≤K) (head : columnSum v K 0=7)
    (second : columnSum v K 1=8) :
    ∃ (u : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (s-1)) u J ∧
      SameIncomingDigits u v J K ∧ SevenImageModes J K u v ∧
      J+1=K ∧ carry (columnSum u J) J=1 ∧
      columnSum u J 0=16 ∧ columnSum u J 1=10 := by
  obtain ⟨u,J,before⟩ := canonical_exists (orbit 196 (s-1))
    (orbit_positive 196 (by decide) (s-1))
  have stepEquation : step (orbit 196 (s-1))=orbit 196 s := by
    change orbit 196 (s-1+1)=orbit 196 s
    rw [show s-1+1=s by omega]
  obtain ⟨edge,modes,classified⟩ := canonical_seven_second_three_or_eight
    (orbit 196 (s-1)) (orbit 196 s) J K 8 u v
    before canonical stepEquation room head second (Or.inr rfl)
  rcases classified with ⟨width,flat,three,values⟩ |
    ⟨width,growing,sixteen,_eight,values⟩
  · subst J
    have fourteen : columnSum u K 1=14 := by
      rcases values with impossible | good <;> omega
    have cap := actual_three_second_le_twelve (s-1) K u (by omega)
      before (by omega) three
    omega
  · have notOne := actual_sixteen_second_ne_one (s-1) J u (by omega)
      before (by omega) sixteen
    have ten : columnSum u J 1=10 := by
      rcases values with one | ten
      · exact False.elim (notOne one)
      · exact ten
    exact ⟨u,J,before,edge,modes,width,growing,sixteen,ten⟩

theorem actual_fourteen_seven_two_flat
    (s K : Nat) (v : Nat → Nat) (time : 2≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 4≤K) (head : columnSum v K 0=14)
    (second : columnSum v K 1=7) :
    ∃ w u : Nat → Nat,
      Canonical (orbit 196 (s-1)) w K ∧
      SameIncomingDigits w v K K ∧
      carry (columnSum w K) K=0 ∧
      columnSum w K 0=7 ∧ columnSum w K 1=3 ∧
      Canonical (orbit 196 (s-2)) u K ∧
      SameIncomingDigits u w K K ∧ SevenImageModes K K u w ∧
      carry (columnSum u K) K=0 ∧
      columnSum u K 0=3 ∧ columnSum u K 1=11 := by
  obtain ⟨w,before,edge,flat,seven,_lowOne,_farOne,_lowTwo,equation⟩ :=
    actual_even_half_predecessor s K 7 7 v (by omega) canonical (by omega)
      head second (Or.inr (Or.inl rfl)) (by intro impossible; omega)
  have bit := edge.carry_bounds (K-2) (by omega)
  have three : columnSum w K 1=3 := by omega
  obtain ⟨u,earlier,previous,modes,previousFlat,previousHead,previousSecond⟩ :=
    actual_seven_three_previous (s-1) K w (by omega) before room seven three
  have actualEarlier : Canonical (orbit 196 (s-2)) u K := by
    simpa only [show s-1-1=s-2 by omega] using earlier
  exact ⟨w,u,before,edge,flat,seven,three,actualEarlier,previous,modes,
    previousFlat,previousHead,previousSecond⟩

theorem actual_fourteen_sixteen_growing_flat
    (s K : Nat) (v : Nat → Nat) (time : 6≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 4≤K) (head : columnSum v K 0=14)
    (second : columnSum v K 1=16) :
    ∃ (w u : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (s-1)) w K ∧
      SameIncomingDigits w v K K ∧
      carry (columnSum w K) K=0 ∧
      columnSum w K 0=7 ∧ columnSum w K 1=8 ∧
      Canonical (orbit 196 (s-2)) u J ∧
      SameIncomingDigits u w J K ∧ SevenImageModes J K u w ∧
      J+1=K ∧ carry (columnSum u J) J=1 ∧
      columnSum u J 0=16 ∧ columnSum u J 1=10 := by
  obtain ⟨w,before,edge,flat,seven,_lowOne,_farOne,_lowTwo,equation⟩ :=
    actual_even_half_predecessor s K 7 16 v (by omega) canonical (by omega)
      head second (Or.inr (Or.inl rfl)) (by intro impossible; omega)
  have bit := edge.carry_bounds (K-2) (by omega)
  have eight : columnSum w K 1=8 := by omega
  obtain ⟨u,J,earlier,previous,modes,width,growing,sixteen,ten⟩ :=
    actual_seven_eight_previous (s-1) K w (by omega) before room seven eight
  have actualEarlier : Canonical (orbit 196 (s-2)) u J := by
    simpa only [show s-1-1=s-2 by omega] using earlier
  exact ⟨w,u,J,before,edge,flat,seven,eight,actualEarlier,previous,modes,
    width,growing,sixteen,ten⟩

#print axioms actual_even_half_predecessor
#print axioms actual_eight_second_ne_zero
#print axioms actual_sixteen_second_ne_one
#print axioms actual_seven_three_previous
#print axioms actual_seven_eight_previous
#print axioms actual_fourteen_seven_two_flat
#print axioms actual_fourteen_sixteen_growing_flat

end Direct196Nongrowth.ActualFourteenSevenSixteenAncestry
