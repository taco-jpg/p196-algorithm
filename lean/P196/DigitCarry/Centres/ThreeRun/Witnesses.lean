import P196.DigitCarry.Centres.ThreeRun.Density

/-! The three literal sharpness controls in REPORT_207 section 6.
These finite terminating examples refute stronger statements; they are
independent of the unbounded proofs in the preceding modules. -/

namespace PaperThreeRun

open Lychrel196 DecimalQuantitativeMass

def actualCarryList (n : Nat) : List Nat :=
  (List.range (decimalLength n+1)).map (fun i =>
    DecimalDigits.carry (fun j => (Agent109.pairWord n)[j]?.getD 0) i)

theorem one_step_bound_sharp :
    decimalLength 47770=5 ∧
    step 47770=55544 ∧ step 55544=100099 ∧
    Agent109.pairWord 47770=[4,14,14,14,4] ∧
    Agent109.pairWord 55544=[9,9,10,9,9] ∧
    Agent109.pairWord 100099=[10,9,0,0,9,10] ∧
    profileRuns 47770=3 ∧ profileRuns 55544=3 ∧ profileRuns 100099=5 ∧
    (∀ t : Fin 5, ¬ Palindrome (orbit 47770 t.val)) ∧
    Palindrome (orbit 47770 5) := by
  simp only [← digits_length]
  decide +kernel

theorem width_five_bound_sharp :
    decimalLength 1990=4 ∧
    (List.range 5).map (orbit 1990)=[1990,2981,4873,8657,16225] ∧
    (List.range 5).map (fun t => Agent109.pairWord (orbit 1990 t))=
      [[1,18,18,1],[3,17,17,3],[7,15,15,7],[15,11,11,15],[6,8,4,8,6]] ∧
    (List.range 5).map (fun t => profileRuns (orbit 1990 t))=[3,3,3,3,5] ∧
    (∀ t : Fin 5, ¬ Palindrome (orbit 1990 t.val)) ∧
    Palindrome (orbit 1990 5) := by
  simp only [← digits_length]
  decide +kernel

theorem isolated_even_control :
    (List.range 4).map (orbit 158)=[158,1009,10010,11011] ∧
    (List.range 3).map (fun t => Agent109.pairWord (orbit 158 t))=
      [[9,10,9],[10,0,0,10],[1,1,0,1,1]] ∧
    (List.range 3).map (fun t => actualCarryList (orbit 158 t))=
      [[0,0,1,1],[0,1,0,0,1],[0,0,0,0,0,0]] ∧
    (∀ t : Fin 3, ¬ Palindrome (orbit 158 t.val)) ∧
    Palindrome (orbit 158 3) := by
  simp only [actualCarryList,← digits_length]
  decide +kernel

end PaperThreeRun

#print axioms PaperThreeRun.one_step_bound_sharp
#print axioms PaperThreeRun.width_five_bound_sharp
#print axioms PaperThreeRun.isolated_even_control
