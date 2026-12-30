import P196.Boundaries.Seam152.CarrySeparation.RepairedEntry

namespace N152CarrySeparation.TerminalPrefixProduct.Cap33Entry
open N152CarrySeparation NeutralEvenBarrier LiteralBridge TerminalPrefixProduct
set_option Elab.async false
set_option maxHeartbeats 4000000

/- An exact spatial entry independent of the later terminal cap. No temporal return is asserted. -/
private def a1 : State7 := ⟨⟨⟨0,0,8⟩,⟨1,1,0⟩,⟨0,0,6⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,⟨0,0,0⟩,⟨0,0,7⟩⟩
private def a2 : State7 := ⟨⟨⟨0,0,3⟩,⟨1,0,0⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨0,0,0⟩⟩,⟨0,0,0⟩,⟨0,1,5⟩⟩
private def a3 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,7⟩⟩,⟨0,1,0⟩,⟨1,1,6⟩⟩
private def a4 : State7 := ⟨⟨⟨0,0,5⟩,⟨0,1,0⟩,⟨1,0,3⟩,⟨0,0,0⟩,⟨0,0,7⟩⟩,⟨1,1,0⟩,⟨1,1,0⟩⟩
private def a5 : State7 := ⟨⟨⟨0,0,5⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,9⟩⟩,⟨1,1,0⟩,⟨1,1,3⟩⟩
private def a6 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,0,0⟩,⟨1,0,3⟩,⟨0,1,0⟩,⟨0,1,0⟩⟩,⟨1,0,0⟩,⟨1,0,7⟩⟩
private def a7 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,6⟩,⟨0,1,0⟩,⟨0,1,0⟩⟩,⟨1,0,0⟩,⟨1,0,9⟩⟩
private def a8 : State7 := ⟨⟨⟨0,0,8⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩⟩,⟨0,0,0⟩,⟨0,0,1⟩⟩
private def a9 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,9⟩⟩,⟨0,1,0⟩,⟨0,1,2⟩⟩
private theorem col0 : Column7 (initial7 0 0 0 0) a1 8 12 6 10 2 3 7 8 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col1 : Column7 a1 a2 3 11 3 9 0 2 4 11 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col2 : Column7 a2 a3 1 4 9 13 7 7 15 10 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col3 : Column7 a3 a4 5 6 13 3 7 14 9 6 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col4 : Column7 a4 a5 5 10 0 4 8 15 12 3 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col5 : Column7 a5 a6 1 6 13 4 9 18 17 11 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col6 : Column7 a6 a7 1 2 5 9 9 9 9 7 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col7 : Column7 a7 a8 8 9 9 15 10 0 1 11 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col8 : Column7 a8 a9 1 9 9 9 9 0 1 2 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col9 : Column7 a9 TwoColumnJoin.s5 8 9 9 9 9 9 9 11 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def prefix0 : List Nat := [8,3,1,5,5,1,1,8,1,8]
def prefix1 : List Nat := [12,11,4,6,10,6,2,9,9,9]
def prefix2 : List Nat := [6,3,9,13,0,13,5,9,9,9]
def prefix3 : List Nat := [10,9,13,3,4,4,9,15,9,9]
def prefix4 : List Nat := [2,0,7,7,8,9,9,10,9,9]
def prefix5 : List Nat := [3,2,7,14,15,18,9,0,0,9]
def prefix6 : List Nat := [7,4,15,9,12,17,9,1,1,9]
def prefix7 : List Nat := [8,11,10,6,3,11,7,11,2,11]

theorem attach_prefix {A B C D E F G H : List Nat}
    (tail : Complete7 TwoColumnJoin.s5 A B C D E F G H) :
    Complete7 (initial7 0 0 0 0)
      (prefix0++A) (prefix1++B) (prefix2++C) (prefix3++D)
      (prefix4++E) (prefix5++F) (prefix6++G) (prefix7++H) :=
  Complete7.cons col0 (Complete7.cons col1 (Complete7.cons col2 (Complete7.cons col3 (Complete7.cons col4 (Complete7.cons col5 (Complete7.cons col6 (Complete7.cons col7 (Complete7.cons col8 (Complete7.cons col9 (tail))))))))))

theorem initial_seven {A B C D E F G H : List Nat}
    (tail : Complete7 TwoColumnJoin.s5 A B C D E F G H) :
    Accept f0 (prefix0++A) (prefix1++B) ∧
    Accept f1 (prefix1++B) (prefix2++C) ∧
    Accept f2 (prefix2++C) (prefix3++D) ∧
    Accept f3 (prefix3++D) (prefix4++E) ∧
    Accept f4 (prefix4++E) (prefix5++F) ∧
    Accept f5 (prefix5++F) (prefix6++G) ∧
    Accept f6 (prefix6++G) (prefix7++H) := by
  apply (seven_literal_iff _ _ _ _ _ _ _ _).mpr
  exact ⟨0,0,0,0,by decide,by decide,by decide,by decide,attach_prefix tail⟩

theorem root_mass (A : List Nat) : (prefix0++A).sum = 41+A.sum := by
  simp only [prefix0,List.cons_append,List.nil_append,List.sum_cons]
  omega

theorem root_width (A : List Nat) : (prefix0++A).length = 10+A.length := by
  simp [prefix0]; omega

theorem phase7_bounded {H : List Nat} (hH : bounded H) : bounded (prefix7++H) := by
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · simp [prefix7] at hx; omega
  · exact hH x hx

#print axioms attach_prefix
#print axioms initial_seven
#print axioms root_mass
#print axioms root_width
#print axioms phase7_bounded
end N152CarrySeparation.TerminalPrefixProduct.Cap33Entry
