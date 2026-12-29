import P196.Foundations.LychrelDigitSums

/-! One fixed physical example, not a claim about orbit 196. The literal rows
come from the saved single forward-only witness cf9b50d1. No inverse, rank,
trajectory search or census is performed here. -/
namespace P196.Direct196Nongrowth.NOPQPhysicalBExample
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def qWord : List Nat := [17,6,7,2,2,0,9,10,0,0,0,0,0,0,0,10,9,0,2,2,7,6,17]
def q (i : Nat) : Nat := qWord.getD i 0

def pWord : List Nat := [8,14,13,9,4,2,10,0,1,0,0,0,0,0,0,1,0,10,2,4,9,13,14,8]
def p (i : Nat) : Nat := pWord.getD i 0

def oWord : List Nat := [17,9,7,9,9,5,0,1,2,0,0,0,0,0,0,2,1,0,5,9,9,7,9,17]
def o (i : Nat) : Nat := oWord.getD i 0

def nWord : List Nat := [8,7,17,16,18,14,5,1,3,2,0,0,0,0,0,2,3,1,5,14,18,16,17,7,8]
def n (i : Nat) : Nat := nWord.getD i 0

def mWord : List Nat := [16,15,15,14,18,9,11,2,6,4,0,0,0,0,0,4,6,2,11,9,18,14,15,15,16]
def m (i : Nat) : Nat := mWord.getD i 0

private theorem admissible_of_checked_word (xs : List Nat)
    (hLength : 0 < xs.length) (hOuter : 0 < xs.getD 0 0)
    (hCheck : (List.range xs.length).all (fun i =>
      decide (xs.getD i 0 ≤ 18 ∧
        xs.getD i 0 = xs.getD (xs.length - 1 - i) 0 ∧
        (i = xs.length - 1 - i → xs.getD i 0 % 2 = 0))) = true) :
    Admissible xs.length (fun i => xs.getD i 0) := by
  refine ⟨hLength, hOuter, ?_, ?_, ?_⟩
  · intro i hi
    have h := of_decide_eq_true
      ((List.all_eq_true.mp hCheck) i (List.mem_range.mpr hi))
    exact h.1
  · intro i hi
    have h := of_decide_eq_true
      ((List.all_eq_true.mp hCheck) i (List.mem_range.mpr hi))
    exact h.2.1
  · intro i hi hMid
    have h := of_decide_eq_true
      ((List.all_eq_true.mp hCheck) i (List.mem_range.mpr hi))
    exact h.2.2 hMid

private theorem map_of_checked (a b : Nat → Nat) (W T : Nat)
    (hCheck : (List.range T).all (fun i =>
      decide (nextColumns a W i = b i)) = true) :
    ∀ i, i < T → nextColumns a W i = b i := by
  intro i hi
  exact of_decide_eq_true
    ((List.all_eq_true.mp hCheck) i (List.mem_range.mpr hi))

private theorem checked_values :
    carry q 23 = 1 ∧
    [q 0,q 1,q 2,q 3,q 4,q 5] = [17,6,7,2,2,0] ∧
    carry p 24 = 0 ∧
    [p 0,p 1,p 2,p 3,p 4,p 5] = [8,14,13,9,4,2] ∧
    carry o 24 = 1 ∧
    [o 0,o 1,o 2,o 3,o 4,o 5] = [17,9,7,9,9,5] ∧
    carry n 25 = 0 ∧
    [n 0,n 1,n 2,n 3,n 4,n 5] = [8,7,17,16,18,14] ∧
    carry m 25 = 1 ∧
    [m 0,m 1,m 2,m 3,m 4,m 5] = [16,15,15,14,18,9] ∧
    p 6 = 10 ∧ o 6 = 0 ∧ n 6 = 5 ∧
    carry p 7 = 1 ∧ carry p 17 = 0 ∧ carry o 18 = 0 ∧ carry o 7 = 0 := by
  decide +kernel

/-- All five rows are admissible and all four SAME maps are physical.
The growing-Q/P-B phase and the first row of the new nine-profile conclusion
are simultaneously realized. No canonical orbit196 ancestry is asserted. -/
theorem physical_B_configuration :
    Admissible 23 q ∧ Admissible 24 p ∧ Admissible 24 o ∧
    Admissible 25 n ∧ Admissible 25 m ∧
    (∀ i, i < 24 → nextColumns q 23 i = p i) ∧
    (∀ i, i < 24 → nextColumns p 24 i = o i) ∧
    (∀ i, i < 25 → nextColumns o 24 i = n i) ∧
    (∀ i, i < 25 → nextColumns n 25 i = m i) ∧
    (carry q 23 = 1 ∧
    [q 0,q 1,q 2,q 3,q 4,q 5] = [17,6,7,2,2,0] ∧
    carry p 24 = 0 ∧
    [p 0,p 1,p 2,p 3,p 4,p 5] = [8,14,13,9,4,2] ∧
    carry o 24 = 1 ∧
    [o 0,o 1,o 2,o 3,o 4,o 5] = [17,9,7,9,9,5] ∧
    carry n 25 = 0 ∧
    [n 0,n 1,n 2,n 3,n 4,n 5] = [8,7,17,16,18,14] ∧
    carry m 25 = 1 ∧
    [m 0,m 1,m 2,m 3,m 4,m 5] = [16,15,15,14,18,9] ∧
    p 6 = 10 ∧ o 6 = 0 ∧ n 6 = 5 ∧
    carry p 7 = 1 ∧ carry p 17 = 0 ∧ carry o 18 = 0 ∧ carry o 7 = 0) := by
  have hq : Admissible 23 q :=
    admissible_of_checked_word qWord (by decide) (by decide) (by decide +kernel)
  have hp : Admissible 24 p :=
    admissible_of_checked_word pWord (by decide) (by decide) (by decide +kernel)
  have ho : Admissible 24 o :=
    admissible_of_checked_word oWord (by decide) (by decide) (by decide +kernel)
  have hn : Admissible 25 n :=
    admissible_of_checked_word nWord (by decide) (by decide) (by decide +kernel)
  have hm : Admissible 25 m :=
    admissible_of_checked_word mWord (by decide) (by decide) (by decide +kernel)
  exact ⟨hq, hp, ho, hn, hm,
    map_of_checked q p 23 24 (by decide +kernel),
    map_of_checked p o 24 24 (by decide +kernel),
    map_of_checked o n 24 25 (by decide +kernel),
    map_of_checked n m 25 25 (by decide +kernel),
    checked_values⟩

end P196.Direct196Nongrowth.NOPQPhysicalBExample
