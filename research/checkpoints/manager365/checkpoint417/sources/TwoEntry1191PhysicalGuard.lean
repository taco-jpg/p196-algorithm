import P196.Direct196History100.Criterion
import P196.Direct196Nongrowth.IncomingEntryFrontier
import P196.Direct196Overflow.MaskPopulation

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
open Direct196Nongrowth.IncomingEntryFrontier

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



theorem final_carry_zero (m j : Nat) (room : j≤physicalWidth m+1) :
    carry (nextColumns (nextColumns (sourceWord m) (physicalWidth m))
      (physicalWidth m+1)) j=0 := by
  have low : ∀ i, i<physicalWidth m+1 →
      nextColumns (nextColumns (sourceWord m) (physicalWidth m))
        (physicalWidth m+1) i≤9 := by
    intro i hi
    rw [second_successor m i hi]
    exact terminal_small m i
  have step : ∀ i, i<physicalWidth m+1 →
      (0 : Nat)=
        (nextColumns (nextColumns (sourceWord m) (physicalWidth m))
          (physicalWidth m+1) i+0)/10 := by
    intro i hi
    have small := low i hi
    omega
  exact (forward_trace_unique
    (nextColumns (nextColumns (sourceWord m) (physicalWidth m)) (physicalWidth m+1))
    (fun _ => 0) (physicalWidth m+1) rfl step j room).symm

theorem physical_center (m : Nat) :
    sourceWord m (2*m+3)=8 ∧
    carry (sourceWord m) (2*m+3)=0 ∧
    carry (sourceWord m) (2*m+4)=0 ∧
    nextColumns (sourceWord m) (physicalWidth m) (2*m+3)=9 ∧
    nextColumns (sourceWord m) (physicalWidth m) (2*m+4)=9 ∧
    carry (nextColumns (sourceWord m) (physicalWidth m)) (2*m+3)=1 ∧
    carry (nextColumns (sourceWord m) (physicalWidth m)) (2*m+4)=1 := by
  have exactWidth : physicalWidth m=4*m+7 := rfl
  have sourceAt : sourceWord m (2*m+3)=8 := by
    rw [source_inner m (2*m+3) (by omega) (by omega),
      if_neg (by omega : ¬ (2*m+3)%2=0)]
  have leftCarry : carry (sourceWord m) (2*m+3)=0 := by
    rw [source_carry m (2*m+3) (by omega),if_neg (by omega)]
  have rightCarry : carry (sourceWord m) (2*m+4)=0 := by
    rw [source_carry m (2*m+4) (by omega),if_neg (by omega)]
  have leftImage : nextColumns (sourceWord m) (physicalWidth m) (2*m+3)=9 := by
    rw [source_successor m (2*m+3) (by omega)]
    simp only [middleWord,if_neg (by omega : ¬ (2*m+3=0 ∨ 2*m+3=physicalWidth m)),
      if_neg (by omega : ¬ (2*m+3=1 ∨ 2*m+3=physicalWidth m-1)),
      if_neg (by omega : ¬ (2*m+3=2 ∨ 2*m+3=physicalWidth m-2))]
  have rightImage : nextColumns (sourceWord m) (physicalWidth m) (2*m+4)=9 := by
    rw [source_successor m (2*m+4) (by omega)]
    simp only [middleWord,if_neg (by omega : ¬ (2*m+4=0 ∨ 2*m+4=physicalWidth m)),
      if_neg (by omega : ¬ (2*m+4=1 ∨ 2*m+4=physicalWidth m-1)),
      if_neg (by omega : ¬ (2*m+4=2 ∨ 2*m+4=physicalWidth m-2))]
  have middleLeft :
      carry (nextColumns (sourceWord m) (physicalWidth m)) (2*m+3)=1 := by
    rw [actual_middle_carry m (2*m+3) (by omega),if_pos (by omega)]
  have middleRight :
      carry (nextColumns (sourceWord m) (physicalWidth m)) (2*m+4)=1 := by
    rw [actual_middle_carry m (2*m+4) (by omega),if_pos (by omega)]
  exact ⟨sourceAt,leftCarry,rightCarry,leftImage,rightImage,middleLeft,middleRight⟩

private theorem alternating_sum (a b k : Nat) :
    DecimalMass.wordSum (fun i => if i%2=0 then a else b) (2*k)=(a+b)*k := by
  induction k with
  | zero => simp [DecimalMass.wordSum]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega]
    simp only [DecimalMass.wordSum,ih]
    have even : (2*k)%2=0 := by omega
    have odd : ¬ (2*k+1)%2=0 := by omega
    rw [if_pos even,if_neg odd,Nat.mul_succ]
    omega

private theorem source_weighted_sum (m a b : Nat) :
    DecimalMass.wordSum
      (fun i => sourceWord m i*(if i%2=0 then a else b)) (physicalWidth m)=
      (a+8*b)*(2*m+1)+23*a+18*b := by
  let weighted : Nat → Nat :=
    fun i => sourceWord m i*(if i%2=0 then a else b)
  have wide := width_room m
  have q0 := source_outer m 0 (Or.inl rfl)
  have q1 := source_second m 1 (Or.inl rfl)
  have first : DecimalMass.wordSum weighted 2=11*a+9*b := by
    change (0+sourceWord m 0*a)+sourceWord m 1*b=11*a+9*b
    rw [q0,q1,Nat.zero_add]
  have block : DecimalMass.wordSum (fun j => weighted (2+j)) (4*m+3)=
      (a+8*b)*(2*m+1)+a := by
    have point : ∀ j, j<4*m+3 →
        weighted (2+j)=(if j%2=0 then a else 8*b) := by
      intro j hj
      have right : 2+j<physicalWidth m-2 := by
        unfold physicalWidth
        omega
      dsimp only [weighted]
      rw [source_inner m (2+j) (by omega) right,
        show (2+j)%2=j%2 by omega]
      by_cases even : j%2=0
      · simp only [if_pos even,Nat.one_mul]
      · simp only [if_neg even]
    rw [DecimalMass.wordSum_congr _ _ _ point,
      show 4*m+3=2*(2*m+1)+1 by omega,DecimalMass.wordSum,
      alternating_sum a (8*b) (2*m+1),
      if_pos (by omega : (2*(2*m+1))%2=0)]
  have upto : DecimalMass.wordSum weighted (physicalWidth m-2)=
      (11*a+9*b)+((a+8*b)*(2*m+1)+a) := by
    rw [show physicalWidth m-2=2+(4*m+3) by
      unfold physicalWidth
      omega]
    rw [DecimalUnboundedMass.wordSum_split,first,block]
  change DecimalMass.wordSum weighted (physicalWidth m)=_
  rw [show physicalWidth m=(physicalWidth m-2)+1+1 by omega]
  change (DecimalMass.wordSum weighted (physicalWidth m-2)+
    weighted (physicalWidth m-2))+weighted (physicalWidth m-2+1)=_
  rw [upto,show physicalWidth m-2+1=physicalWidth m-1 by omega]
  dsimp only [weighted]
  rw [source_second m (physicalWidth m-2) (Or.inr rfl),
    source_outer m (physicalWidth m-1) (Or.inr rfl)]
  have even : (physicalWidth m-1)%2=0 := by
    unfold physicalWidth
    omega
  have odd : ¬ (physicalWidth m-2)%2=0 := by
    unfold physicalWidth
    omega
  rw [if_neg odd,if_pos even]
  omega

theorem source_word_mass (m : Nat) :
    DecimalMass.wordSum (sourceWord m) (physicalWidth m)=18*m+50 := by
  have h := source_weighted_sum m 1 1
  simp only [ite_self,Nat.mul_one] at h
  omega

theorem canonical_digit_mass (m n : Nat) (d : Nat → Nat)
    (canonical : Canonical n d (physicalWidth m))
    (columns : ∀ i, i<physicalWidth m →
      columnSum d (physicalWidth m) i=sourceWord m i) :
    DecimalMass.digitSum n=9*m+25 := by
  have same := DecimalMass.wordSum_congr (columnSum d (physicalWidth m))
    (sourceWord m) (physicalWidth m) columns
  rw [DecimalMass.wordSum_columns,source_word_mass m] at same
  have mass := DecimalMass.digitSum_value d (physicalWidth m) canonical.2.1
  rw [canonical.2.2.2] at mass
  omega

private theorem value_mod_eleven (q : Nat → Nat) (L : Nat) :
    value q L%11=
      DecimalMass.wordSum (fun i => q i*(if i%2=0 then 1 else 10)) L%11 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    have power := congrArg (fun x : Nat => x%11) (AstraModular.ten_pow_mod99 L)
    rw [Nat.mod_mod_of_dvd _ (by decide : 11∣99)] at power
    simp only [value,DecimalMass.wordSum,Nat.add_mod,Nat.mul_mod,ih,power]

theorem source_value_residue (m : Nat) :
    value (sourceWord m) (physicalWidth m)%11=(8*m+20)%11 := by
  have h := value_mod_eleven (sourceWord m) (physicalWidth m)
  rw [source_weighted_sum m 1 10] at h
  omega

theorem canonical_residue (m n : Nat) (d : Nat → Nat)
    (canonical : Canonical n d (physicalWidth m))
    (columns : ∀ i, i<physicalWidth m →
      columnSum d (physicalWidth m) i=sourceWord m i) :
    n%11=(4*m+10)%11 ∧ DecimalMass.digitSum n%9=7 := by
  have numeric := step_eq_word_value n d (sourceWord m)
    (physicalWidth m) canonical columns
  have residue := AstraModular.step_mod_of_dvd99 11 n d
    (physicalWidth m) (by decide) canonical
  have odd : ¬ physicalWidth m%2=0 := by
    unfold physicalWidth
    omega
  rw [if_neg odd,numeric,source_value_residue m] at residue
  have mass := canonical_digit_mass m n d canonical columns
  constructor
  · omega
  · omega

/-- Necessary filters only. This theorem assumes the actual row;
it does not construct an occurrence or its earlier first-hit history. -/
theorem actual_row_filters (m u : Nat) (d : Nat → Nat)
    (late : 6≤u)
    (canonical : Canonical (orbit 196 u) d (physicalWidth m))
    (columns : ∀ i, i<physicalWidth m →
      columnSum d (physicalWidth m) i=sourceWord m i) :
    m%11=3 ∧ u%6=0 := by
  have residues := canonical_residue m (orbit 196 u) d canonical columns
  have eleven := AstraModular.orbit_mod11_eq_zero_of_six_le
    196 u (by decide) late
  have phase := P196.Direct196Overflow.Population.orbit_mass_phase u
  rw [residues.2] at phase
  refine ⟨by omega, ?_⟩
  by_cases zeroPhase : u%6=0
  · exact zeroPhase
  · simp only [P196.Direct196Overflow.Population.phase,if_neg zeroPhase] at phase
    split at phase
    all_goals try omega
    all_goals try split at phase
    all_goals try omega
    all_goals try split at phase
    all_goals try omega
    all_goals try split at phase
    all_goals omega

/-
The canonical representative above is an arbitrary positive integer.
The missing original G_K2 premise is a SAME-row canonical realization at
orbit 196 (t-2), joined to all original first-hit/minimality and later-row
premises. Neither that occurrence nor its negation is proved here.
-/

/- OPEN family-attachment exclusion query. No proof, axiom, occurrence,
first-hit realization, or source-level closure of G_K2 is supplied. -/
#check ((∀ (m t L : Nat) (d : Nat → Nat),
    110 ≤ t → Canonical (orbit 196 t) d L →
    (∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) →
    Palindrome (orbit 196 (t + 1)) →
    ∀ (W : Nat) (e g : Nat → Nat),
    carry (columnSum d L) L = 0 →
    (∀ i, i < L → columnSum d L i ≤ 9) →
    Canonical (orbit 196 (t - 2)) g W →
    carry (columnSum g W) W = 1 →
    (∀ u, t - 2 < u → u ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K = 0) →
    IncomingEntryProfiledRun t L 2 W d e g →
    W=physicalWidth m →
    (∀ i, i<W → columnSum g W i=sourceWord m i) → False) : Prop)

#print axioms source_admissible
#print axioms source_carry
#print axioms source_successor
#print axioms middle_carry
#print axioms actual_middle_carry
#print axioms second_successor
#print axioms full_physical_guard
#print axioms has_canonical_realization

#print axioms source_word_mass
#print axioms canonical_digit_mass
#print axioms source_value_residue
#print axioms canonical_residue
#print axioms actual_row_filters

#print axioms final_carry_zero
#print axioms physical_center

end Direct196Nongrowth.TwoEntry1191PhysicalGuard
