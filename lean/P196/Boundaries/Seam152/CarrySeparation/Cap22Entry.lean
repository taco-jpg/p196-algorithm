import P196.Boundaries.Seam152.CarrySeparation.RepairedEntry

namespace N152CarrySeparation.TerminalPrefixProduct.Cap22Entry
open N152CarrySeparation NeutralEvenBarrier LiteralBridge TerminalPrefixProduct
set_option Elab.async false
set_option maxHeartbeats 4000000

/- New actual nine-column entry. Later caps remain separate obligations. -/
private def a1 : State7 := ⟨⟨⟨0,0,8⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨1,1,0⟩,⟨0,0,2⟩⟩,⟨0,0,0⟩,⟨0,0,7⟩⟩
private def a2 : State7 := ⟨⟨⟨0,0,7⟩,⟨1,1,0⟩,⟨1,0,2⟩,⟨1,1,0⟩,⟨0,0,0⟩⟩,⟨0,0,0⟩,⟨0,0,4⟩⟩
private def a3 : State7 := ⟨⟨⟨0,0,6⟩,⟨1,1,0⟩,⟨0,1,9⟩,⟨1,1,0⟩,⟨0,0,4⟩⟩,⟨0,0,0⟩,⟨0,1,9⟩⟩
private def a4 : State7 := ⟨⟨⟨0,0,9⟩,⟨1,1,0⟩,⟨1,0,2⟩,⟨1,0,0⟩,⟨0,1,4⟩⟩,⟨0,1,0⟩,⟨1,0,5⟩⟩
private def a5 : State7 := ⟨⟨⟨0,0,1⟩,⟨1,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩⟩,⟨1,0,0⟩,⟨0,1,7⟩⟩
private def a6 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,7⟩,⟨0,1,0⟩,⟨1,1,6⟩⟩,⟨0,0,0⟩,⟨1,1,2⟩⟩
private def a7 : State7 := ⟨⟨⟨0,0,8⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,2⟩⟩,⟨0,0,0⟩,⟨1,0,8⟩⟩
private def a8 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,9⟩⟩,⟨0,1,0⟩,⟨0,1,6⟩⟩
private theorem col0 : Column7 (initial7 0 0 0 0) a1 8 12 6 10 2 3 7 8 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col1 : Column7 a1 a2 7 15 12 9 0 2 4 11 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col2 : Column7 a2 a3 6 13 8 11 4 4 8 12 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col3 : Column7 a3 a4 9 15 12 11 3 7 15 14 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col4 : Column7 a4 a5 1 10 1 4 9 13 6 12 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col5 : Column7 a5 a6 1 2 6 7 15 5 11 8 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col6 : Column7 a6 a7 8 9 9 16 12 9 18 11 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col7 : Column7 a7 a8 1 9 9 9 9 2 5 14 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col8 : Column7 a8 TwoColumnJoin.s5 8 9 9 9 9 9 9 15 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def prefix0 : List Nat := [8,7,6,9,1,1,8,1,8]
def prefix1 : List Nat := [12,15,13,15,10,2,9,9,9]
def prefix2 : List Nat := [6,12,8,12,1,6,9,9,9]
def prefix3 : List Nat := [10,9,11,11,4,7,16,9,9]
def prefix4 : List Nat := [2,0,4,3,9,15,12,9,9]
def prefix5 : List Nat := [3,2,4,7,13,5,9,2,9]
def prefix6 : List Nat := [7,4,8,15,6,11,18,5,9]
def prefix7 : List Nat := [8,11,12,14,12,8,11,14,15]

theorem attach_prefix {A B C D E F G H : List Nat}
    (tail : Complete7 TwoColumnJoin.s5 A B C D E F G H) :
    Complete7 (initial7 0 0 0 0)
      (prefix0++A) (prefix1++B) (prefix2++C) (prefix3++D)
      (prefix4++E) (prefix5++F) (prefix6++G) (prefix7++H) :=
  Complete7.cons col0 (Complete7.cons col1 (Complete7.cons col2 (Complete7.cons col3 (Complete7.cons col4 (Complete7.cons col5 (Complete7.cons col6 (Complete7.cons col7 (Complete7.cons col8 (tail)))))))))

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

theorem root_mass (A : List Nat) : (prefix0++A).sum = 49+A.sum := by
  simp only [prefix0,List.cons_append,List.nil_append,List.sum_cons]
  omega

theorem root_width (A : List Nat) : (prefix0++A).length = 9+A.length := by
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
end N152CarrySeparation.TerminalPrefixProduct.Cap22Entry
