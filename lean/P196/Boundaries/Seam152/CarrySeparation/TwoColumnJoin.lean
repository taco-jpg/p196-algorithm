import P196.Boundaries.Seam152.CarrySeparation.SevenFrameLiteralBridge

namespace N152CarrySeparation.TerminalPrefixProduct.TwoColumnJoin
open N152CarrySeparation NeutralEvenBarrier LiteralBridge TerminalPrefixProduct
set_option Elab.async false
set_option maxHeartbeats 4000000

/-! Exact two-distinct-state spatial return connecting the initial seven frames to the existing x=12 continuation. The periodic block changes width, not temporal phase. -/

def s0 : State7 := ⟨⟨⟨1,0,3⟩,⟨1,1,0⟩,⟨0,0,4⟩,⟨1,1,0⟩,⟨0,0,1⟩⟩,⟨1,0,0⟩,⟨0,0,1⟩⟩
def s1 : State7 := ⟨⟨⟨0,0,8⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,⟨0,0,0⟩,⟨0,1,8⟩⟩
def s2 : State7 := ⟨⟨⟨0,0,9⟩,⟨1,0,0⟩,⟨1,0,5⟩,⟨1,0,0⟩,⟨0,1,6⟩⟩,⟨0,0,0⟩,⟨1,1,5⟩⟩
def s3 : State7 := ⟨⟨⟨0,0,0⟩,⟨1,0,0⟩,⟨1,0,9⟩,⟨0,1,0⟩,⟨1,0,2⟩⟩,⟨0,0,0⟩,⟨1,0,6⟩⟩
def s4 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,5⟩,⟨1,1,0⟩,⟨1,0,9⟩⟩,⟨0,1,0⟩,⟨0,1,6⟩⟩
def s5 : State7 := ⟨⟨⟨0,0,8⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,9⟩⟩,⟨0,1,0⟩,⟨0,1,0⟩⟩
private def s6 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,9⟩⟩,⟨0,1,0⟩,⟨0,1,0⟩⟩
private def s7 : State7 := ⟨⟨⟨0,0,8⟩,⟨1,1,0⟩,⟨1,1,4⟩,⟨0,1,0⟩,⟨0,0,8⟩⟩,⟨1,1,0⟩,⟨1,0,7⟩⟩
private def s8 : State7 := ⟨⟨⟨0,0,9⟩,⟨1,1,0⟩,⟨1,0,6⟩,⟨1,0,0⟩,⟨0,1,3⟩⟩,⟨1,0,0⟩,⟨0,1,2⟩⟩
private def s9 : State7 := ⟨⟨⟨0,1,1⟩,⟨1,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1,0,5⟩⟩,⟨0,0,0⟩,⟨1,1,8⟩⟩
private def s10 : State7 := ⟨⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,2⟩⟩,⟨0,0,0⟩,⟨1,1,7⟩⟩
private def s11 : State7 := ⟨⟨⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,5⟩⟩,⟨0,0,0⟩,⟨1,1,3⟩⟩
private def s12 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,5⟩,⟨0,0,0⟩,⟨1,1,1⟩⟩,⟨0,0,0⟩,⟨1,0,0⟩⟩
private def s13 : State7 := ⟨⟨⟨0,1,5⟩,⟨0,0,0⟩,⟨1,1,1⟩,⟨0,0,0⟩,⟨1,0,0⟩⟩,⟨0,0,0⟩,⟨0,1,5⟩⟩

theorem init_eq : s0 = initial7 0 0 0 0 := rfl
private theorem loop_distinct : s5 ≠ s6 := by decide

theorem prefixCol0 : Column7 s0 s1 8 12 6 10 2 3 7 8 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
theorem prefixCol1 : Column7 s1 s2 9 17 15 12 5 7 14 12 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
theorem prefixCol2 : Column7 s2 s3 0 9 9 5 12 8 16 12 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
theorem prefixCol3 : Column7 s3 s4 1 1 4 14 9 2 5 12 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
theorem prefixCol4 : Column7 s4 s5 8 9 9 14 9 9 9 15 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem loopCol0 : Column7 s5 s6 1 9 9 9 9 9 9 9 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem loopCol1 : Column7 s6 s5 8 9 9 9 9 9 9 9 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem suffixCol0 : Column7 s5 s7 8 16 13 3 8 18 17 7 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem suffixCol1 : Column7 s7 s8 9 17 16 11 2 10 1 9 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem suffixCol2 : Column7 s8 s9 0 9 0 7 15 8 17 9 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem suffixCol3 : Column7 s9 s10 9 10 1 1 2 8 16 15 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem suffixCol4 : Column7 s10 s11 10 0 1 2 4 6 12 10 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem suffixCol5 : Column7 s11 s12 1 2 4 5 10 5 10 4 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem suffixCol6 : Column7 s12 s13 4 5 10 5 10 2 4 5 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

private theorem finish : End7 s13 := ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

def grow (tile tail : List Nat) : Nat → List Nat
  | 0 => tail
  | n+1 => tile ++ grow tile tail n

private theorem suffixPath : Complete7 s5 [8,9,0,9,10,1,4] [16,17,9,10,0,2,5] [13,16,0,1,1,4,10] [3,11,7,1,2,5,5] [8,2,15,2,4,10,10] [18,10,8,8,6,5,2] [17,1,17,16,12,10,4] [7,9,9,15,10,4,5] :=
  Complete7.cons suffixCol0 (Complete7.cons suffixCol1 (Complete7.cons suffixCol2 (Complete7.cons suffixCol3 (Complete7.cons suffixCol4 (Complete7.cons suffixCol5 (Complete7.cons suffixCol6 (Complete7.end_ finish)))))))

theorem loopPath (n : Nat) : Complete7 s5 (grow [1,8] [8,9,0,9,10,1,4] n) (grow [9,9] [16,17,9,10,0,2,5] n) (grow [9,9] [13,16,0,1,1,4,10] n) (grow [9,9] [3,11,7,1,2,5,5] n) (grow [9,9] [8,2,15,2,4,10,10] n) (grow [9,9] [18,10,8,8,6,5,2] n) (grow [9,9] [17,1,17,16,12,10,4] n) (grow [9,9] [7,9,9,15,10,4,5] n) := by
  induction n with
  | zero => exact suffixPath
  | succ n ih =>
    exact Complete7.cons loopCol0 (Complete7.cons loopCol1 ih)

def Q0 (n : Nat) : List Nat := [8,9,0,1,8] ++ grow [1,8] [8,9,0,9,10,1,4] n
def Q1 (n : Nat) : List Nat := [12,17,9,1,9] ++ grow [9,9] [16,17,9,10,0,2,5] n
def Q2 (n : Nat) : List Nat := [6,15,9,4,9] ++ grow [9,9] [13,16,0,1,1,4,10] n
def Q3 (n : Nat) : List Nat := [10,12,5,14,14] ++ grow [9,9] [3,11,7,1,2,5,5] n
def Q4 (n : Nat) : List Nat := [2,5,12,9,9] ++ grow [9,9] [8,2,15,2,4,10,10] n
def Q5 (n : Nat) : List Nat := [3,7,8,2,9] ++ grow [9,9] [18,10,8,8,6,5,2] n
def Q6 (n : Nat) : List Nat := [7,14,16,5,9] ++ grow [9,9] [17,1,17,16,12,10,4] n
def Q7 (n : Nat) : List Nat := [8,12,12,12,15] ++ grow [9,9] [7,9,9,15,10,4,5] n

theorem complete (n : Nat) : Complete7 (initial7 0 0 0 0) (Q0 n) (Q1 n) (Q2 n) (Q3 n) (Q4 n) (Q5 n) (Q6 n) (Q7 n) := by
  rw [← init_eq]
  exact Complete7.cons prefixCol0 (Complete7.cons prefixCol1 (Complete7.cons prefixCol2 (Complete7.cons prefixCol3 (Complete7.cons prefixCol4 (loopPath n)))))

theorem initial_seven (n : Nat) : Accept f0 (Q0 n) (Q1 n) ∧
    Accept f1 (Q1 n) (Q2 n) ∧
    Accept f2 (Q2 n) (Q3 n) ∧
    Accept f3 (Q3 n) (Q4 n) ∧
    Accept f4 (Q4 n) (Q5 n) ∧
    Accept f5 (Q5 n) (Q6 n) ∧
    Accept f6 (Q6 n) (Q7 n) := by
  apply (seven_literal_iff _ _ _ _ _ _ _ _).mpr
  exact ⟨0,0,0,0,by decide,by decide,by decide,by decide,complete n⟩

theorem grow_length (tile tail : List Nat) (n : Nat) : (grow tile tail n).length = tile.length*n+tail.length := by
  induction n with
  | zero => simp [grow]
  | succ n ih => simp [grow,ih,Nat.mul_succ]; omega

theorem widths (n : Nat) : (Q0 n).length = 12+2*n ∧
    (Q1 n).length = 12+2*n ∧
    (Q2 n).length = 12+2*n ∧
    (Q3 n).length = 12+2*n ∧
    (Q4 n).length = 12+2*n ∧
    (Q5 n).length = 12+2*n ∧
    (Q6 n).length = 12+2*n ∧
    (Q7 n).length = 12+2*n := by
  simp [Q0,Q1,Q2,Q3,Q4,Q5,Q6,Q7,grow_length]; omega

def M (n : Nat) : List Nat := [12,12,15] ++ grow [9,9] [7,9,9,15] n

private theorem grow_suffix (tile tail S : List Nat) (n : Nat) :
    grow tile (tail++S) n = grow tile tail n ++ S := by
  induction n with
  | zero => rfl
  | succ n ih => simp [grow,ih,List.append_assoc]

theorem attained (n : Nat) : Q7 n = [8,12] ++ M n ++ [10,4,5] := by
  unfold Q7 M
  change [8,12,12,12,15] ++ grow [9,9] ([7,9,9,15]++[10,4,5]) n = _
  rw [grow_suffix]
  simp [List.append_assoc]

private theorem M_bounded (n : Nat) : bounded (M n) := by
  have h : bounded (grow [9,9] [7,9,9,15] n) := by
    induction n with
    | zero => intro x hx; simp [grow] at hx; omega
    | succ n ih =>
      intro x hx
      change x ∈ [9,9] ++ grow [9,9] [7,9,9,15] n at hx
      rcases List.mem_append.mp hx with h|h
      · simp at h; omega
      · exact ih x h
  intro x hx
  unfold M at hx
  rcases List.mem_append.mp hx with hx|hx
  · simp at hx; omega
  · exact h x hx

/-- A spatial loop does not change the root mass class. The concrete
join is not in the selected N228 root residue-two branch. -/
theorem root_mass (n : Nat) : (Q0 n).sum = 67 + 9*n := by
  have h : (grow [1,8] [8,9,0,9,10,1,4] n).sum = 41 + 9*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change 1 + (8 + (grow [1,8] [8,9,0,9,10,1,4] n).sum) = _
      omega
  change 8 + (9 + (0 + (1 + (8 + (grow [1,8] [8,9,0,9,10,1,4] n).sum)))) = _
  omega

theorem root_mass_residue (n : Nat) : (Q0 n).sum % 9 = 4 := by
  rw [root_mass]
  omega

theorem width18_root_residue : (Q0 3).length = 18 ∧ (Q0 3).sum % 9 = 4 := by
  exact ⟨(widths 3).1,root_mass_residue 3⟩

#print axioms root_mass
#print axioms root_mass_residue
#print axioms width18_root_residue
#print axioms loop_distinct
#print axioms complete
#print axioms initial_seven
#print axioms widths
#print axioms attained
end N152CarrySeparation.TerminalPrefixProduct.TwoColumnJoin
