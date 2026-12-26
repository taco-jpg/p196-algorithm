import P196.Boundaries.Seam152.CarrySeparation.TwoColumnJoin

namespace N152CarrySeparation.TerminalPrefixProduct.AlternateEntry
open N152CarrySeparation NeutralEvenBarrier LiteralBridge TerminalPrefixProduct
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- A selected-residue entry bypassing the obstructed old s2 state. -/
def a1 : State7 := ⟨⟨⟨0,0,8⟩,⟨1,1,0⟩,⟨0,0,6⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,⟨0,0,0⟩,⟨0,0,7⟩⟩
def a2 : State7 := ⟨⟨⟨0,0,3⟩,⟨1,0,0⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨0,0,0⟩⟩,⟨0,0,0⟩,⟨0,1,5⟩⟩
def a3 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,7⟩⟩,⟨0,1,0⟩,⟨1,0,5⟩⟩
def a4 : State7 := ⟨⟨⟨0,0,4⟩,⟨0,1,0⟩,⟨1,0,1⟩,⟨0,0,0⟩,⟨0,1,4⟩⟩,⟨1,0,0⟩,⟨0,1,1⟩⟩
def a5 : State7 := ⟨⟨⟨0,0,8⟩,⟨1,1,0⟩,⟨0,1,6⟩,⟨0,1,0⟩,⟨1,0,5⟩⟩,⟨1,0,0⟩,⟨0,1,0⟩⟩
def a6 : State7 := ⟨⟨⟨0,0,9⟩,⟨1,0,0⟩,⟨1,0,5⟩,⟨1,0,0⟩,⟨0,1,3⟩⟩,⟨0,0,0⟩,⟨1,1,8⟩⟩
def a7 : State7 := ⟨⟨⟨0,0,0⟩,⟨1,0,0⟩,⟨1,0,9⟩,⟨0,1,0⟩,⟨1,0,2⟩⟩,⟨0,0,0⟩,⟨1,0,0⟩⟩
def a8 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,5⟩,⟨1,1,0⟩,⟨1,0,9⟩⟩,⟨0,1,0⟩,⟨0,1,6⟩⟩

theorem col0 : Column7 (initial7 0 0 0 0) a1 8 12 6 10 2 3 7 8 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
theorem col1 : Column7 a1 a2 3 11 3 9 0 2 4 11 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
theorem col2 : Column7 a2 a3 1 4 9 13 7 7 15 10 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
theorem col3 : Column7 a3 a4 4 5 11 1 3 10 0 6 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
theorem col4 : Column7 a4 a5 8 12 5 7 15 9 9 10 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
theorem col5 : Column7 a5 a6 9 17 15 11 2 8 17 7 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
theorem col6 : Column7 a6 a7 0 9 9 5 12 5 10 9 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
theorem col7 : Column7 a7 a8 1 1 4 14 9 2 5 6 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
theorem col8 : Column7 a8 TwoColumnJoin.s5 8 9 9 14 9 9 9 15 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem bypass_s2 : a2 ≠ TwoColumnJoin.s2 := by decide

def Q0 (n : Nat) : List Nat := [8,3,1,4,8,9,0,1,8] ++ TwoColumnJoin.grow [1,8] [8,9,0,9,10,1,4] n
def Q1 (n : Nat) : List Nat := [12,11,4,5,12,17,9,1,9] ++ TwoColumnJoin.grow [9,9] [16,17,9,10,0,2,5] n
def Q2 (n : Nat) : List Nat := [6,3,9,11,5,15,9,4,9] ++ TwoColumnJoin.grow [9,9] [13,16,0,1,1,4,10] n
def Q3 (n : Nat) : List Nat := [10,9,13,1,7,11,5,14,14] ++ TwoColumnJoin.grow [9,9] [3,11,7,1,2,5,5] n
def Q4 (n : Nat) : List Nat := [2,0,7,3,15,2,12,9,9] ++ TwoColumnJoin.grow [9,9] [8,2,15,2,4,10,10] n
def Q5 (n : Nat) : List Nat := [3,2,7,10,9,8,5,2,9] ++ TwoColumnJoin.grow [9,9] [18,10,8,8,6,5,2] n
def Q6 (n : Nat) : List Nat := [7,4,15,0,9,17,10,5,9] ++ TwoColumnJoin.grow [9,9] [17,1,17,16,12,10,4] n
def Q7 (n : Nat) : List Nat := [8,11,10,6,10,7,9,6,15] ++ TwoColumnJoin.grow [9,9] [7,9,9,15,10,4,5] n

theorem complete (n : Nat) : Complete7 (initial7 0 0 0 0) (Q0 n) (Q1 n) (Q2 n) (Q3 n) (Q4 n) (Q5 n) (Q6 n) (Q7 n) := by
  exact Complete7.cons col0 (Complete7.cons col1 (Complete7.cons col2 (Complete7.cons col3 (Complete7.cons col4 (Complete7.cons col5 (Complete7.cons col6 (Complete7.cons col7 (Complete7.cons col8 (TwoColumnJoin.loopPath n)))))))))

theorem initial_seven (n : Nat) : Accept f0 (Q0 n) (Q1 n) ∧
    Accept f1 (Q1 n) (Q2 n) ∧ Accept f2 (Q2 n) (Q3 n) ∧
    Accept f3 (Q3 n) (Q4 n) ∧ Accept f4 (Q4 n) (Q5 n) ∧
    Accept f5 (Q5 n) (Q6 n) ∧ Accept f6 (Q6 n) (Q7 n) := by
  apply (seven_literal_iff _ _ _ _ _ _ _ _).mpr
  exact ⟨0,0,0,0,by decide,by decide,by decide,by decide,complete n⟩

theorem root_width (n : Nat) : (Q0 n).length = 16+2*n := by
  simp [Q0,TwoColumnJoin.grow_length]; omega

theorem root_mass (n : Nat) : (Q0 n).sum = 83+9*n := by
  have h : (TwoColumnJoin.grow [1,8] [8,9,0,9,10,1,4] n).sum = 41+9*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change 1+(8+(TwoColumnJoin.grow [1,8] [8,9,0,9,10,1,4] n).sum)=_
      omega
  change 8+(3+(1+(4+(8+(9+(0+(1+(8+(TwoColumnJoin.grow [1,8] [8,9,0,9,10,1,4] n).sum))))))))= _
  omega

theorem selected_root (n : Nat) : (Q0 n).sum % 9 = 2 := by
  rw [root_mass]; omega

theorem width18_selected : (Q0 1).length=18 ∧ (Q0 1).sum % 9=2 := by
  exact ⟨root_width 1,selected_root 1⟩

#print axioms bypass_s2
#print axioms complete
#print axioms initial_seven
#print axioms root_width
#print axioms root_mass
#print axioms selected_root
#print axioms width18_selected
end N152CarrySeparation.TerminalPrefixProduct.AlternateEntry
