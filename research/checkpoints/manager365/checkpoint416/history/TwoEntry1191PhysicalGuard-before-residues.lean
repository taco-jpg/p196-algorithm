import P196.Direct196History100.Criterion

/-!
SOURCE_ONLY_UNCOMPILED.
One symbolic physical family for the exact original carry clock 100.
The full SourceGuard is proved through the existing original criterion.
No Canonical (orbit 196 t), first-hit premise, or seed occurrence is asserted.
All carry profiles below are proved from their zero inlet by the original
forward_trace_unique theorem; they are not independently chosen ports.
-/
namespace Direct196Nongrowth.TwoEntry1191PhysicalGuard

open Lychrel196 DecimalDigits FoldedDecimal Direct196History100

set_option autoImplicit false
set_option Elab.async false

def physicalWidth (m : Nat) : Nat := 4*m+7

def sourceWord (m i : Nat) : Nat :=
  if i=0 ∨ i=physicalWidth m-1 then 11
  else if i=1 ∨ i=physicalWidth m-2 then 9
  else if i%2=0 then 1 else 8

def middleWord (m i : Nat) : Nat :=
  if i=0 ∨ i=physicalWidth m then 2
  else if i=1 ∨ i=physicalWidth m-1 then 1
  else if i=2 ∨ i=physicalWidth m-2 then 11 else 9

def terminalWord (m i : Nat) : Nat :=
  if i=0 ∨ i=physicalWidth m then 4
  else if i=1 ∨ i=2 ∨ i=physicalWidth m-2 ∨ i=physicalWidth m-1
    then 3 else 0

private theorem width_room (m : Nat) : 7≤physicalWidth m := by
  unfold physicalWidth
  omega

private theorem source_outer (m i : Nat)
    (atEnd : i=0 ∨ i=physicalWidth m-1) : sourceWord m i=11 := by
  simp only [sourceWord, if_pos atEnd]

private theorem source_second (m i : Nat)
    (atSecond : i=1 ∨ i=physicalWidth m-2) : sourceWord m i=9 := by
  have room := width_room m
  have notEnd : ¬ (i=0 ∨ i=physicalWidth m-1) := by omega
  simp only [sourceWord, if_neg notEnd, if_pos atSecond]

private theorem source_inner (m i : Nat)
    (left : 2≤i) (right : i<physicalWidth m-2) :
    sourceWord m i=(if i%2=0 then 1 else 8) := by
  have notEnd : ¬ (i=0 ∨ i=physicalWidth m-1) := by omega
  have notSecond : ¬ (i=1 ∨ i=physicalWidth m-2) := by omega
  simp only [sourceWord, if_neg notEnd, if_neg notSecond]

private theorem source_symmetric (m : Nat) :
    ∀ i, i<physicalWidth m →
      sourceWord m i=sourceWord m (physicalWidth m-1-i) := by
  intro i hi
  have room := width_room m
  have outer :
      (physicalWidth m-1-i=0 ∨ physicalWidth m-1-i=physicalWidth m-1) ↔
      (i=0 ∨ i=physicalWidth m-1) := by omega
  have second :
      (physicalWidth m-1-i=1 ∨ physicalWidth m-1-i=physicalWidth m-2) ↔
      (i=1 ∨ i=physicalWidth m-2) := by omega
  have parity : (physicalWidth m-1-i)%2=i%2 := by
    have exactWidth : physicalWidth m=4*m+7 := rfl
    omega
  simp only [sourceWord, outer, second, parity]

theorem source_admissible (m : Nat) :
    Admissible (physicalWidth m) (sourceWord m) := by
  have room := width_room m
  refine ⟨by omega, ?_, ?_, source_symmetric m, ?_⟩
  · simp [sourceWord]
  · intro i hi
    simp only [sourceWord]
    split
    all_goals try split
    all_goals try split
    all_goals omega
  · intro i hi center
    have exactWidth : physicalWidth m=4*m+7 := rfl
    have odd : i%2=1 := by omega
    have notEnd : ¬ (i=0 ∨ i=physicalWidth m-1) := by omega
    have notSecond : ¬ (i=1 ∨ i=physicalWidth m-2) := by omega
    simp [sourceWord, notEnd, notSecond, odd]

theorem source_carry (m j : Nat) (room : j≤physicalWidth m) :
    carry (sourceWord m) j=
      (if j=1 ∨ j=2 ∨ j=physicalWidth m then 1 else 0) := by
  let carryProfile : Nat → Nat :=
    fun i => if i=1 ∨ i=2 ∨ i=physicalWidth m then 1 else 0
  have wide := width_room m
  have zero : carryProfile 0=0 := by
    dsimp only [carryProfile]
    rw [if_neg (by omega)]
  have step : ∀ i, i<physicalWidth m →
      carryProfile (i+1)=(sourceWord m i+carryProfile i)/10 := by
    intro i hi
    dsimp only [carryProfile]
    simp only [sourceWord]
    split
    all_goals try split
    all_goals try split
    all_goals try split
    all_goals try split
    all_goals omega
  exact (forward_trace_unique (sourceWord m) carryProfile
    (physicalWidth m) zero step j room).symm

private theorem source_growing (m : Nat) :
    carry (sourceWord m) (physicalWidth m)=1 := by
  simpa using source_carry m (physicalWidth m) (Nat.le_refl _)

theorem source_successor (m i : Nat) (room : i<physicalWidth m+1) :
    nextColumns (sourceWord m) (physicalWidth m) i=middleWord m i := by
  have wide := width_room m
  have grow := source_growing m
  have sym := source_symmetric m
  have c1 : carry (sourceWord m) 1=1 := by
    simpa using source_carry m 1 (by omega)
  have c2 : carry (sourceWord m) 2=1 := by
    simpa using source_carry m 2 (by omega)
  have cz (j : Nat) (left : 3≤j) (right : j<physicalWidth m) :
      carry (sourceWord m) j=0 := by
    rw [source_carry m j (by omega), if_neg (by omega)]
  have q0 := source_outer m 0 (Or.inl rfl)
  have q1 := source_second m 1 (Or.inl rfl)
  have q2 : sourceWord m 2=1 := by
    simpa using source_inner m 2 (by omega) (by omega)
  have image0 : nextColumns (sourceWord m) (physicalWidth m) 0=2 := by
    have h := next_column_overflow_outer (sourceWord m) (physicalWidth m)
      (by omega) grow
    rw [c1,q0] at h
    omega
  have image1 : nextColumns (sourceWord m) (physicalWidth m) 1=1 := by
    have h := next_column_overflow_interior (sourceWord m) (physicalWidth m)
      1 (by decide) (by omega) sym grow
    rw [show physicalWidth m-1+1=physicalWidth m by omega] at h
    change nextColumns (sourceWord m) (physicalWidth m) 1+
      10*(carry (sourceWord m) 2+carry (sourceWord m) (physicalWidth m))=
      sourceWord m 1+sourceWord m 0+carry (sourceWord m) 1+
        carry (sourceWord m) (physicalWidth m-1) at h
    rw [c2,grow,q1,q0,c1,cz (physicalWidth m-1) (by omega) (by omega)] at h
    omega
  have image2 : nextColumns (sourceWord m) (physicalWidth m) 2=11 := by
    have h := next_column_overflow_interior (sourceWord m) (physicalWidth m)
      2 (by decide) (by omega) sym grow
    rw [show physicalWidth m-2+1=physicalWidth m-1 by omega] at h
    change nextColumns (sourceWord m) (physicalWidth m) 2+
      10*(carry (sourceWord m) 3+carry (sourceWord m) (physicalWidth m-1))=
      sourceWord m 2+sourceWord m 1+carry (sourceWord m) 2+
        carry (sourceWord m) (physicalWidth m-2) at h
    rw [cz 3 (by omega) (by omega),
      cz (physicalWidth m-1) (by omega) (by omega),q2,q1,c2,
      cz (physicalWidth m-2) (by omega) (by omega)] at h
    omega
  have imageSym (j : Nat) (hj : j<physicalWidth m+1) :
      nextColumns (sourceWord m) (physicalWidth m) j=
      nextColumns (sourceWord m) (physicalWidth m) (physicalWidth m-j) := by
    have h := columnSum_symmetric (extended (sourceWord m) (physicalWidth m))
      (physicalWidth m+1) j hj
    simpa only [nextColumns,grow,Nat.one_ne_zero,if_false,Nat.add_sub_cancel] using h
  by_cases outer : i=0 ∨ i=physicalWidth m
  · have value : nextColumns (sourceWord m) (physicalWidth m) i=2 := by
      rcases outer with h | h
      · simpa only [h] using image0
      · rw [h,imageSym (physicalWidth m) (by omega),Nat.sub_self]
        exact image0
    simpa only [middleWord,if_pos outer] using value
  by_cases second : i=1 ∨ i=physicalWidth m-1
  · have value : nextColumns (sourceWord m) (physicalWidth m) i=1 := by
      rcases second with h | h
      · simpa only [h] using image1
      · rw [h,imageSym (physicalWidth m-1) (by omega),
          show physicalWidth m-(physicalWidth m-1)=1 by omega]
        exact image1
    simpa only [middleWord,if_neg outer,if_pos second] using value
  by_cases third : i=2 ∨ i=physicalWidth m-2
  · have value : nextColumns (sourceWord m) (physicalWidth m) i=11 := by
      rcases third with h | h
      · simpa only [h] using image2
      · rw [h,imageSym (physicalWidth m-2) (by omega),
          show physicalWidth m-(physicalWidth m-2)=2 by omega]
        exact image2
    simpa only [middleWord,if_neg outer,if_neg second,if_pos third] using value
  · have lowRoom : 3≤i := by omega
    have highRoom : i≤physicalWidth m-3 := by omega
    have h := next_column_overflow_interior (sourceWord m) (physicalWidth m)
      i (by omega) (by omega) sym grow
    rw [cz (i+1) (by omega) (by omega),
      cz (physicalWidth m-i+1) (by omega) (by omega),
      cz i (by omega) (by omega),
      cz (physicalWidth m-i) (by omega) (by omega)] at h
    have adjacent : sourceWord m i+sourceWord m (i-1)=9 := by
      rw [source_inner m i (by omega) (by omega),
        source_inner m (i-1) (by omega) (by omega)]
      have parity : i%2+(i-1)%2=1 := by omega
      by_cases even : i%2=0
      · rw [if_pos even,if_neg (by omega : ¬ (i-1)%2=0)]
      · rw [if_neg even,if_pos (by omega : (i-1)%2=0)]
    have value : nextColumns (sourceWord m) (physicalWidth m) i=9 := by omega
    simpa only [middleWord,if_neg outer,if_neg second,if_neg third] using value

theorem middle_carry (m j : Nat) (room : j≤physicalWidth m+1) :
    carry (middleWord m) j=(if 3≤j ∧ j<physicalWidth m then 1 else 0) := by
  let carryProfile : Nat → Nat := fun i => if 3≤i ∧ i<physicalWidth m then 1 else 0
  have wide := width_room m
  have zero : carryProfile 0=0 := by simp [carryProfile]
  have step : ∀ i, i<physicalWidth m+1 →
      carryProfile (i+1)=(middleWord m i+carryProfile i)/10 := by
    intro i hi
    dsimp only [carryProfile]
    simp only [middleWord]
    split
    all_goals try split
    all_goals try split
    all_goals try split
    all_goals try split
    all_goals omega
  exact (forward_trace_unique (middleWord m) carryProfile
    (physicalWidth m+1) zero step j room).symm

theorem actual_middle_carry (m j : Nat) (room : j≤physicalWidth m+1) :
    carry (nextColumns (sourceWord m) (physicalWidth m)) j=
      (if 3≤j ∧ j<physicalWidth m then 1 else 0) := by
  rw [carry_congr_upto (nextColumns (sourceWord m) (physicalWidth m))
    (middleWord m) (physicalWidth m+1) (source_successor m) j room]
  exact middle_carry m j room

private theorem middle_flat (m : Nat) :
    carry (nextColumns (sourceWord m) (physicalWidth m)) (physicalWidth m+1)=0 := by
  rw [actual_middle_carry m (physicalWidth m+1) (Nat.le_refl _),
    if_neg (by omega)]

theorem second_successor (m i : Nat) (room : i<physicalWidth m+1) :
    nextColumns (nextColumns (sourceWord m) (physicalWidth m))
      (physicalWidth m+1) i=terminalWord m i := by
  have wide := width_room m
  have grow := source_growing m
  have sym :
      ∀ j, j<physicalWidth m+1 →
        nextColumns (sourceWord m) (physicalWidth m) j=
        nextColumns (sourceWord m) (physicalWidth m) (physicalWidth m+1-1-j) := by
    intro j hj
    have h := columnSum_symmetric (extended (sourceWord m) (physicalWidth m))
      (physicalWidth m+1) j hj
    simpa only [nextColumns,grow,Nat.one_ne_zero,if_false] using h
  have cell := folded_emission_no_overflow
    (nextColumns (sourceWord m) (physicalWidth m)) (physicalWidth m+1) i
    room sym (middle_flat m)
  rw [show physicalWidth m+1-1-i=physicalWidth m-i by omega,
    source_successor m i room,
    actual_middle_carry m i (by omega),
    actual_middle_carry m (physicalWidth m-i) (by omega)] at cell
  rw [cell]
  simp only [middleWord,terminalWord]
  split
  all_goals try omega
  all_goals try split
  all_goals try omega
  all_goals try split
  all_goals try omega
  all_goals try split
  all_goals try omega
  all_goals try split
  all_goals try omega
  all_goals try split
  all_goals try omega
  all_goals try split
  all_goals omega

private theorem terminal_small (m i : Nat) : terminalWord m i≤9 := by
  simp only [terminalWord]
  split
  all_goals try split
  all_goals omega

theorem full_physical_guard (m : Nat) :
    Admissible (physicalWidth m) (sourceWord m) ∧
    carry (sourceWord m) (physicalWidth m)=1 ∧
    carry (nextColumns (sourceWord m) (physicalWidth m)) (physicalWidth m+1)=0 ∧
    (∀ i, i<physicalWidth m+1 →
      nextColumns (sourceWord m) (physicalWidth m) i=middleWord m i) ∧
    (∀ i, i<physicalWidth m+1 →
      nextColumns (nextColumns (sourceWord m) (physicalWidth m))
        (physicalWidth m+1) i=terminalWord m i) ∧
    (∀ i, i<physicalWidth m+1 →
      nextColumns (nextColumns (sourceWord m) (physicalWidth m))
        (physicalWidth m+1) i≤9) ∧
    SourceGuard (sourceWord m) (physicalWidth m) := by
  have low : ∀ i, i<physicalWidth m+1 →
      nextColumns (nextColumns (sourceWord m) (physicalWidth m))
        (physicalWidth m+1) i≤9 := by
    intro i hi
    rw [second_successor m i hi]
    exact terminal_small m i
  have fullGuard := (hundred_small_iff_sourceGuard (sourceWord m) (physicalWidth m)
    (source_admissible m).1 (source_symmetric m) (source_growing m)
    (middle_flat m)).mp low
  exact ⟨source_admissible m,source_growing m,middle_flat m,
    source_successor m,second_successor m,low,fullGuard⟩

theorem has_canonical_realization (m : Nat) :
    ∃ n d, 0<n ∧ Canonical n d (physicalWidth m) ∧
      ∀ i, i<physicalWidth m → columnSum d (physicalWidth m) i=sourceWord m i := by
  have ad := source_admissible m
  exact valid_word_realizable (sourceWord m) (physicalWidth m)
    ad.1 ad.2.1 ad.2.2.1 ad.2.2.2.1 ad.2.2.2.2

/-
The canonical representative above is an arbitrary positive integer.
The missing original G_K2 premise is a SAME-row canonical realization at
orbit 196 (t-2), joined to all original first-hit/minimality and later-row
premises. Neither that occurrence nor its negation is proved here.
-/

#print axioms source_admissible
#print axioms source_carry
#print axioms source_successor
#print axioms middle_carry
#print axioms actual_middle_carry
#print axioms second_successor
#print axioms full_physical_guard
#print axioms has_canonical_realization

end Direct196Nongrowth.TwoEntry1191PhysicalGuard
