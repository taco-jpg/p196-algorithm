import P196.Boundaries.Seam152.CarrySeparation.RepairedEntry
import P196.Boundaries.Seam76.LiteralBridge.Adapter

namespace N152CarrySeparation.TerminalPrefixProduct.ReturnEntry14
open N152CarrySeparation NeutralEvenBarrier LiteralBridge TerminalPrefixProduct
open MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 4000000

/- Exact fourteen-column entry from the saved depth4 bridge. This module
proves the reusable initial seven edges only; it makes no temporal return claim. -/
private def a1 : State7 := ⟨⟨⟨0,0,8⟩,⟨1,1,0⟩,⟨0,0,6⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,⟨0,0,0⟩,⟨0,0,7⟩⟩
private def a2 : State7 := ⟨⟨⟨0,0,3⟩,⟨1,0,0⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨0,0,0⟩⟩,⟨0,0,0⟩,⟨0,0,4⟩⟩
private def a3 : State7 := ⟨⟨⟨0,1,6⟩,⟨0,0,0⟩,⟨1,1,8⟩,⟨1,1,0⟩,⟨0,0,4⟩⟩,⟨0,0,0⟩,⟨0,1,9⟩⟩
private def a4 : State7 := ⟨⟨⟨1,0,0⟩,⟨0,0,0⟩,⟨1,0,2⟩,⟨1,0,0⟩,⟨0,1,4⟩⟩,⟨0,1,0⟩,⟨1,0,5⟩⟩
private def a5 : State7 := ⟨⟨⟨1,0,9⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩⟩,⟨1,0,0⟩,⟨0,1,7⟩⟩
private def a6 : State7 := ⟨⟨⟨0,0,3⟩,⟨1,0,0⟩,⟨0,1,7⟩,⟨0,1,0⟩,⟨1,1,6⟩⟩,⟨0,1,0⟩,⟨1,0,2⟩⟩
private def a7 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,2⟩⟩,⟨0,1,0⟩,⟨1,0,9⟩⟩
private def a8 : State7 := ⟨⟨⟨0,0,5⟩,⟨0,1,0⟩,⟨1,0,3⟩,⟨0,0,0⟩,⟨0,0,7⟩⟩,⟨1,1,0⟩,⟨0,1,2⟩⟩
private def a9 : State7 := ⟨⟨⟨0,0,5⟩,⟨1,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,9⟩⟩,⟨1,1,0⟩,⟨1,1,3⟩⟩
private def a10 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,0,0⟩,⟨1,0,3⟩,⟨0,1,0⟩,⟨0,1,0⟩⟩,⟨1,0,0⟩,⟨1,0,7⟩⟩
private def a11 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,6⟩,⟨0,1,0⟩,⟨0,1,0⟩⟩,⟨1,0,0⟩,⟨1,0,9⟩⟩
private def a12 : State7 := ⟨⟨⟨0,0,8⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩⟩,⟨0,0,0⟩,⟨0,0,1⟩⟩
private def a13 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,9⟩⟩,⟨0,1,0⟩,⟨0,1,2⟩⟩
private theorem col0 : Column7 (initial7 0 0 0 0) a1 8 12 6 10 2 3 7 8 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col1 : Column7 a1 a2 3 11 3 9 0 2 4 11 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col2 : Column7 a2 a3 5 8 17 11 4 4 8 12 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col3 : Column7 a3 a4 10 6 12 11 3 7 15 14 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col4 : Column7 a4 a5 9 0 1 4 9 13 6 12 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col5 : Column7 a5 a6 3 13 6 7 15 5 12 9 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col6 : Column7 a6 a7 1 4 9 16 12 9 9 2 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col7 : Column7 a7 a8 5 6 13 3 7 10 1 11 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col8 : Column7 a8 a9 5 10 0 4 8 15 12 4 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col9 : Column7 a9 a10 1 6 13 4 9 18 17 11 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col10 : Column7 a10 a11 1 2 5 9 9 9 9 7 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col11 : Column7 a11 a12 8 9 9 15 10 0 1 11 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col12 : Column7 a12 a13 1 9 9 9 9 0 1 2 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col13 : Column7 a13 TwoColumnJoin.s5 8 9 9 9 9 9 9 11 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def prefix0 : List Nat := [8,3,5,10,9,3,1,5,5,1,1,8,1,8]
def prefix1 : List Nat := [12,11,8,6,0,13,4,6,10,6,2,9,9,9]
def prefix2 : List Nat := [6,3,17,12,1,6,9,13,0,13,5,9,9,9]
def prefix3 : List Nat := [10,9,11,11,4,7,16,3,4,4,9,15,9,9]
def prefix4 : List Nat := [2,0,4,3,9,15,12,7,8,9,9,10,9,9]
def prefix5 : List Nat := [3,2,4,7,13,5,9,10,15,18,9,0,0,9]
def prefix6 : List Nat := [7,4,8,15,6,12,9,1,12,17,9,1,1,9]
def prefix7 : List Nat := [8,11,12,14,12,9,2,11,4,11,7,11,2,11]

theorem attach_prefix {A B C D E F G H : List Nat}
    (tail : Complete7 TwoColumnJoin.s5 A B C D E F G H) :
    Complete7 (initial7 0 0 0 0)
      (prefix0++A) (prefix1++B) (prefix2++C) (prefix3++D)
      (prefix4++E) (prefix5++F) (prefix6++G) (prefix7++H) :=
  Complete7.cons col0 (Complete7.cons col1 (Complete7.cons col2 (Complete7.cons col3 (Complete7.cons col4 (Complete7.cons col5 (Complete7.cons col6 (Complete7.cons col7 (Complete7.cons col8 (Complete7.cons col9 (Complete7.cons col10 (Complete7.cons col11 (Complete7.cons col12 (Complete7.cons col13 (tail))))))))))))))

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

theorem original_initial_seven {A B C D E F G H : List Nat}
    (tail : Complete7 TwoColumnJoin.s5 A B C D E F G H) :
    mwedgeOK 10 (localEdge 0 (prefix0++A) (prefix1++B)) = true ∧
    mwedgeOK 10 (localEdge 1 (prefix1++B) (prefix2++C)) = true ∧
    mwedgeOK 10 (localEdge 2 (prefix2++C) (prefix3++D)) = true ∧
    mwedgeOK 10 (localEdge 3 (prefix3++D) (prefix4++E)) = true ∧
    mwedgeOK 10 (localEdge 4 (prefix4++E) (prefix5++F)) = true ∧
    mwedgeOK 10 (localEdge 5 (prefix5++F) (prefix6++G)) = true ∧
    mwedgeOK 10 (localEdge 6 (prefix6++G) (prefix7++H)) = true := by
  apply (N76LiteralBridge.seven_original_iff_complete _ _ _ _ _ _ _ _).mpr
  exact ⟨0,0,0,0,by decide,by decide,by decide,by decide,attach_prefix tail⟩

theorem root_mass (A : List Nat) : (prefix0++A).sum = 68+A.sum := by
  simp only [prefix0,List.cons_append,List.nil_append,List.sum_cons]
  omega

theorem root_width (A : List Nat) : (prefix0++A).length = 14+A.length := by
  simp [prefix0]; omega

theorem phase7_bounded {H : List Nat} (hH : bounded H) : bounded (prefix7++H) := by
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · simp [prefix7] at hx; omega
  · exact hH x hx

#print axioms attach_prefix
#print axioms initial_seven
#print axioms original_initial_seven
#print axioms root_mass
#print axioms root_width
#print axioms phase7_bounded
end N152CarrySeparation.TerminalPrefixProduct.ReturnEntry14
