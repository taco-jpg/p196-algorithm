import P196.Boundaries.Seam152.CarrySeparation.RepairedEntry

namespace N152CarrySeparation.TerminalPrefixProduct.Cap19Entry
open N152CarrySeparation NeutralEvenBarrier LiteralBridge TerminalPrefixProduct
set_option Elab.async false
set_option maxHeartbeats 4000000

/- New entry into s5, keeping the repaired suffix as a separate obligation. -/
private def a1 : State7 := ⟨⟨⟨0,0,8⟩,⟨1,1,0⟩,⟨0,0,6⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,⟨0,0,0⟩,⟨0,0,7⟩⟩
private def a2 : State7 := ⟨⟨⟨0,0,3⟩,⟨1,1,0⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨0,1,2⟩⟩,⟨0,1,0⟩,⟨0,0,7⟩⟩
private def a3 : State7 := ⟨⟨⟨0,0,6⟩,⟨1,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩⟩,⟨1,0,0⟩,⟨0,0,2⟩⟩
private def a4 : State7 := ⟨⟨⟨0,0,6⟩,⟨1,0,0⟩,⟨0,1,6⟩,⟨0,1,0⟩,⟨1,0,1⟩⟩,⟨0,0,0⟩,⟨0,1,4⟩⟩
private def a5 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,0,0⟩,⟨1,0,5⟩,⟨1,1,0⟩,⟨0,0,3⟩⟩,⟨0,0,0⟩,⟨1,1,1⟩⟩
private def a6 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,6⟩,⟨1,1,0⟩,⟨0,1,5⟩⟩,⟨0,0,0⟩,⟨1,1,5⟩⟩
private def a7 : State7 := ⟨⟨⟨0,0,8⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,1⟩⟩,⟨0,0,0⟩,⟨1,0,2⟩⟩
private def a8 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,9⟩⟩,⟨0,1,0⟩,⟨0,1,4⟩⟩
private theorem col0 : Column7 (initial7 0 0 0 0) a1 8 12 6 10 2 3 7 8 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col1 : Column7 a1 a2 3 11 4 10 1 3 7 14 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col2 : Column7 a2 a3 6 9 0 4 9 11 2 9 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col3 : Column7 a3 a4 6 12 5 5 11 1 3 5 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col4 : Column7 a4 a5 1 7 15 11 3 5 10 4 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col5 : Column7 a5 a6 1 2 5 11 4 7 14 6 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col6 : Column7 a6 a7 8 9 9 15 11 6 12 8 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col7 : Column7 a7 a8 1 9 9 9 9 1 3 6 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col8 : Column7 a8 TwoColumnJoin.s5 8 9 9 9 9 9 9 13 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem attach_prefix {A B C D E F G H : List Nat}
    (tail : Complete7 TwoColumnJoin.s5 A B C D E F G H) :
    Complete7 (initial7 0 0 0 0)
      ([8,3,6,6,1,1,8,1,8]++A)
      ([12,11,9,12,7,2,9,9,9]++B)
      ([6,4,0,5,15,5,9,9,9]++C)
      ([10,10,4,5,11,11,15,9,9]++D)
      ([2,1,9,11,3,4,11,9,9]++E)
      ([3,3,11,1,5,7,6,1,9]++F)
      ([7,7,2,3,10,14,12,3,9]++G)
      ([8,14,9,5,4,6,8,6,13]++H) :=
  Complete7.cons col0 (Complete7.cons col1 (Complete7.cons col2 (Complete7.cons col3 (Complete7.cons col4 (Complete7.cons col5 (Complete7.cons col6 (Complete7.cons col7 (Complete7.cons col8 (tail)))))))))

def Q0 (n : Nat) := [8,3,6,6,1,1,8,1,8] ++ RepairedEntry.rest0 n
def Q1 (n : Nat) := [12,11,9,12,7,2,9,9,9] ++ RepairedEntry.rest1 n
def Q2 (n : Nat) := [6,4,0,5,15,5,9,9,9] ++ RepairedEntry.rest2 n
def Q3 (n : Nat) := [10,10,4,5,11,11,15,9,9] ++ RepairedEntry.rest3 n
def Q4 (n : Nat) := [2,1,9,11,3,4,11,9,9] ++ RepairedEntry.rest4 n
def Q5 (n : Nat) := [3,3,11,1,5,7,6,1,9] ++ RepairedEntry.rest5 n
def Q6 (n : Nat) := [7,7,2,3,10,14,12,3,9] ++ RepairedEntry.rest6 n
def Q7 (n : Nat) := [8,14,9,5,4,6,8,6,13] ++ RepairedEntry.rest7 n

theorem complete (n : Nat) : Complete7 (initial7 0 0 0 0) (Q0 n) (Q1 n) (Q2 n) (Q3 n) (Q4 n) (Q5 n) (Q6 n) (Q7 n) :=
  attach_prefix (RepairedEntry.tail_complete n)

theorem initial_seven (n : Nat) : Accept f0 (Q0 n) (Q1 n) ∧
    Accept f1 (Q1 n) (Q2 n) ∧ Accept f2 (Q2 n) (Q3 n) ∧
    Accept f3 (Q3 n) (Q4 n) ∧ Accept f4 (Q4 n) (Q5 n) ∧
    Accept f5 (Q5 n) (Q6 n) ∧ Accept f6 (Q6 n) (Q7 n) := by
  apply (seven_literal_iff _ _ _ _ _ _ _ _).mpr
  exact ⟨0,0,0,0,by decide,by decide,by decide,by decide,complete n⟩

theorem root_mass (n : Nat) : (Q0 n).sum=155+9*n := by
  have h := RepairedEntry.root_mass n
  simp only [RepairedEntry.Q0,List.cons_append,List.nil_append,List.sum_cons] at h
  simp only [Q0,List.cons_append,List.nil_append,List.sum_cons]
  omega

theorem root_width (n : Nat) : (Q0 n).length=27+2*n := by
  have h := RepairedEntry.root_width n
  simp only [RepairedEntry.Q0,List.length_append,List.length_cons,List.length_nil] at h
  simp only [Q0,List.length_append,List.length_cons,List.length_nil]
  omega

theorem selected_root (n : Nat) : (Q0 n).sum%9=2 := by
  rw [root_mass]; omega

theorem Q7_bounded (n : Nat) : bounded (Q7 n) := by
  have h := RepairedEntry.Q7_bounded n
  intro x hx
  unfold Q7 at hx
  rcases List.mem_append.mp hx with hx|hx
  · simp at hx; omega
  · apply h x; exact List.mem_append_right _ hx

#print axioms attach_prefix
#print axioms complete
#print axioms initial_seven
#print axioms root_mass
#print axioms root_width
#print axioms selected_root
#print axioms Q7_bounded
end N152CarrySeparation.TerminalPrefixProduct.Cap19Entry
