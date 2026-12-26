import P196.Boundaries.Seam152.CarrySeparation.NeutralEvenBarrier

/-! A paid nonneutral defect repairs the preceding even window. Unlike an
odd-neutral gauge substitution, this changes the later odd image. The
middle consists of an arbitrary number of genuine 2,7 source tiles. -/
namespace N152CarrySeparation.NeutralEvenRepair
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier
set_option Elab.async false

def run : Nat → List Nat
  | 0 => []
  | n+1 => 2::7::run n

def leftWord : List Nat := [11,11,18,9,12,7]
def rightWord : List Nat := [0,0,9,10,9,1,11,13,10,1]
def sourceWord (n : Nat) := leftWord ++ run n ++ rightWord
def defectWord (n : Nat) := List.replicate (2*n) 9 ++ [7]
def targetWord (n : Nat) := terminalPrefix ++ defectWord n ++ terminalSuffix

theorem run_length (n : Nat) : (run n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run,ih]; omega

theorem run_bounded (n : Nat) : ∀ x ∈ run n,x≤18 := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    intro x hx
    simp only [run,List.mem_cons] at hx
    rcases hx with rfl|rfl|hx
    · decide
    · decide
    · exact ih x hx

theorem run_norm (n : Nat) : exitCarry (run n) 0=0 ∧ digits (run n) 0=run n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ⟨ih.1,by simp [run,digits,ih.2]⟩

theorem reverse_run_norm (n : Nat) :
    exitCarry (run n).reverse 0=0 ∧ digits (run n).reverse 0=(run n).reverse := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    constructor
    · simp only [run,List.reverse_cons,exit_append,ih.1]; decide
    · simp only [run,List.reverse_cons,digits_append,exit_append,ih.1,ih.2]
      rfl

theorem source_bounded (n : Nat) : ∀ x ∈ sourceWord n,x≤18 := by
  intro x hx
  simp only [sourceWord,leftWord,rightWord,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with (hx|hx)|hx
  · omega
  · exact run_bounded n x hx
  · omega

theorem source_width (n : Nat) : (sourceWord n).length=16+2*n := by
  simp [sourceWord,leftWord,rightWord,run_length]; omega

theorem target_width (n : Nat) : (targetWord n).length=16+2*n := by
  simp [targetWord,terminalPrefix,terminalSuffix,defectWord]; omega

theorem low_source (n : Nat) :
    exitCarry (sourceWord n) 0=0 ∧
    digits (sourceWord n) 0=[1,2,9,0,3,8]++run n++[0,0,9,0,0,2,1,4,1,2] := by
  constructor
  · simp only [sourceWord,exit_append,show exitCarry leftWord 0=0 by decide,(run_norm n).1]
    decide
  · simp only [sourceWord,digits_append,exit_append,show exitCarry leftWord 0=0 by decide,
      (run_norm n).1,(run_norm n).2]
    rfl

theorem high_source (n : Nat) :
    exitCarry (sourceWord n).reverse 0=1 ∧
    (digits (sourceWord n).reverse 0).reverse=[2,2,9,0,2,7]++run n++[0,1,0,0,9,2,2,4,0,1] := by
  constructor
  · simp only [sourceWord,List.reverse_append,exit_append,show exitCarry rightWord.reverse 0=0 by decide,
      (reverse_run_norm n).1]
    decide
  · simp only [sourceWord,List.reverse_append,digits_append,exit_append,
      show exitCarry rightWord.reverse 0=0 by decide,(reverse_run_norm n).1,
      (reverse_run_norm n).2,List.reverse_reverse,List.append_assoc]
    rfl

theorem zip_run (n : Nat) (A B : List Nat) :
    List.zipWith (·+·) (run n++A) (7::(run n++B)) =
      List.replicate (2*n) 9 ++ List.zipWith (·+·) A (7::B) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : 2*(n+1)=2*n+2 := by omega
    rw [he,List.replicate_succ,List.replicate_succ]
    simp only [run,List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,ih]

/-- Exact complete even window, including the final discarded 5. The
source is bounded, and both carries are computed, not selected. -/
theorem repaired_even_window (n : Nat) :
    window (sourceWord n) 0 0
      [4+exitCarry (sourceWord n) 0]
      [1+exitCarry (sourceWord n).reverse 0] [] = targetWord n++[5] := by
  unfold window
  rw [(low_source n).1,(low_source n).2,(high_source n).1,(high_source n).2]
  simp only [Nat.add_zero,Nat.reduceAdd,List.append_nil,List.append_assoc,List.cons_append,
    List.nil_append,List.zipWith_cons_cons]
  rw [zip_run]
  simp [targetWord,terminalPrefix,terminalSuffix,defectWord,List.append_assoc]

/-- The neutral span remains genuinely neutral in the odd image; exactly
one nonneutral output 15 is introduced. Both actual exits are retained. -/
theorem defect_odd_image (n : Nat) :
    exitCarry (defectWord n) 1=0 ∧ exitCarry (defectWord n).reverse 0=0 ∧
    NeutralRunInverse.aligned (defectWord n) 1 0=List.replicate (2*n) 9++[15] := by
  have hroute := route_to_actual (route_nines 3 (2*n) (Or.inr rfl)) (by decide)
  have hl : exitCarry (List.replicate (2*n) 9) 1=1 := hroute.2.1
  have hh : exitCarry (List.replicate (2*n) 9).reverse 0=0 := hroute.2.2.1
  have hm : NeutralRunInverse.aligned (List.replicate (2*n) 9) 1 0=List.replicate (2*n) 9 := by
    simpa using hroute.2.2.2
  refine ⟨?_,?_,?_⟩
  · simp only [defectWord,exit_append,hl]; decide
  · simp only [defectWord,List.reverse_append,exit_append,show exitCarry [7].reverse 0=0 by decide,hh]
  · simp only [defectWord,aligned_append,hl,show exitCarry [7].reverse 0=0 by decide,hm]; rfl

#print axioms source_bounded
#print axioms source_width
#print axioms target_width
#print axioms low_source
#print axioms high_source
#print axioms repaired_even_window
#print axioms defect_odd_image
end N152CarrySeparation.NeutralEvenRepair
