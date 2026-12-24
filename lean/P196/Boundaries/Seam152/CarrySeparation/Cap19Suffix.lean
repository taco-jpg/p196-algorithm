import P196.Boundaries.Seam152.CarrySeparation.Cap19Entry

namespace N152CarrySeparation.TerminalPrefixProduct.Cap19Suffix
open N152CarrySeparation NeutralEvenBarrier LiteralBridge TerminalPrefixProduct
set_option Elab.async false
set_option maxHeartbeats 4000000

/- Exact new spatial terminal path. The known prefix and six-column loop
   remain imported, and no phase-7-or-later acceptance is asserted here. -/
private def s1 : State7 := ⟨⟨⟨0,0,8⟩,⟨1,1,0⟩,⟨1,1,4⟩,⟨0,1,0⟩,⟨0,0,8⟩⟩,⟨1,1,0⟩,⟨1,0,7⟩⟩
private def s2 : State7 := ⟨⟨⟨0,0,9⟩,⟨1,1,0⟩,⟨1,0,6⟩,⟨1,0,0⟩,⟨0,1,3⟩⟩,⟨1,0,0⟩,⟨0,1,2⟩⟩
private def s3 : State7 := ⟨⟨⟨0,0,0⟩,⟨1,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1,0,5⟩⟩,⟨0,0,0⟩,⟨1,1,8⟩⟩
private def s4 : State7 := ⟨⟨⟨0,0,9⟩,⟨1,1,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩⟩,⟨0,0,0⟩,⟨1,0,2⟩⟩
private def s5 : State7 := ⟨⟨⟨0,0,8⟩,⟨1,0,0⟩,⟨1,1,6⟩,⟨0,1,0⟩,⟨1,1,4⟩⟩,⟨0,0,0⟩,⟨0,1,9⟩⟩
private def s6 : State7 := ⟨⟨⟨0,0,0⟩,⟨0,1,0⟩,⟨1,1,9⟩,⟨1,0,0⟩,⟨1,0,0⟩⟩,⟨0,0,0⟩,⟨1,0,0⟩⟩
private def s7 : State7 := ⟨⟨⟨0,0,9⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨1,0,9⟩⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩
private def s8 : State7 := ⟨⟨⟨0,0,5⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩⟩,⟨1,0,0⟩,⟨0,0,2⟩⟩
private def s9 : State7 := ⟨⟨⟨0,0,9⟩,⟨1,1,0⟩,⟨1,0,0⟩,⟨0,0,0⟩,⟨0,1,3⟩⟩,⟨0,0,0⟩,⟨0,1,8⟩⟩
private def s10 : State7 := ⟨⟨⟨0,0,3⟩,⟨1,0,0⟩,⟨0,1,6⟩,⟨0,1,0⟩,⟨1,1,4⟩⟩,⟨0,0,0⟩,⟨1,1,3⟩⟩
private def s11 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩⟩,⟨0,0,0⟩,⟨1,0,0⟩⟩
private def s12 : State7 := ⟨⟨⟨0,1,5⟩,⟨0,0,0⟩,⟨1,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩⟩,⟨0,0,0⟩,⟨0,1,5⟩⟩
private theorem col0 : Column7 TwoColumnJoin.s5 s1 8 16 13 3 8 18 17 7 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col1 : Column7 s1 s2 9 17 16 11 2 10 1 9 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col2 : Column7 s2 s3 0 9 0 7 15 8 17 9 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col3 : Column7 s3 s4 9 9 0 0 0 6 12 11 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col4 : Column7 s4 s5 8 17 15 6 13 4 8 11 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col5 : Column7 s5 s6 0 8 18 15 10 5 10 9 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col6 : Column7 s6 s7 9 9 9 9 9 0 1 2 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col7 : Column7 s7 s8 5 14 9 0 1 11 2 3 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col8 : Column7 s8 s9 9 14 10 1 2 3 7 9 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col9 : Column7 s9 s10 3 12 5 6 13 6 12 10 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col10 : Column7 s10 s11 1 4 9 15 10 5 10 4 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col11 : Column7 s11 s12 4 5 10 0 1 2 4 5 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

private theorem finish : End7 s12 := ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

def suffix0 : List Nat := [8,9,0,9,8,0,9,5,9,3,1,4]
def suffix1 : List Nat := [16,17,9,9,17,8,9,14,14,12,4,5]
def suffix2 : List Nat := [13,16,0,0,15,18,9,9,10,5,9,10]
def suffix3 : List Nat := [3,11,7,0,6,15,9,0,1,6,15,0]
def suffix4 : List Nat := [8,2,15,0,13,10,9,1,2,13,10,1]
def suffix5 : List Nat := [18,10,8,6,4,5,0,11,3,6,5,2]
def suffix6 : List Nat := [17,1,17,12,8,10,1,2,7,12,10,4]
def suffix7 : List Nat := [7,9,9,11,11,9,2,3,9,10,4,5]

theorem suffix_complete : Complete7 TwoColumnJoin.s5 suffix0 suffix1 suffix2 suffix3 suffix4 suffix5 suffix6 suffix7 :=
  Complete7.cons col0 (Complete7.cons col1 (Complete7.cons col2 (Complete7.cons col3 (Complete7.cons col4 (Complete7.cons col5 (Complete7.cons col6 (Complete7.cons col7 (Complete7.cons col8 (Complete7.cons col9 (Complete7.cons col10 (Complete7.cons col11 (Complete7.end_ finish))))))))))))

theorem root_mass : suffix0.sum = 65 := rfl
theorem root_width : suffix0.length = 12 := rfl
theorem right_interface : suffix7 = [7,9,9,11,11] ++ [9,2,3,9,10,4,5] := rfl
theorem suffix7_bounded : bounded suffix7 := by
  intro x hx; simp [suffix7] at hx; omega

/- Only composition of the imported, already known six-column loop. -/
def tail0 : List Nat := WidthEighteenRepair.tile0 ++ (WidthEighteenRepair.tile0 ++ (WidthEighteenRepair.tile0 ++ suffix0))
def tail1 : List Nat := WidthEighteenRepair.tile1 ++ (WidthEighteenRepair.tile1 ++ (WidthEighteenRepair.tile1 ++ suffix1))
def tail2 : List Nat := WidthEighteenRepair.tile2 ++ (WidthEighteenRepair.tile2 ++ (WidthEighteenRepair.tile2 ++ suffix2))
def tail3 : List Nat := WidthEighteenRepair.tile3 ++ (WidthEighteenRepair.tile3 ++ (WidthEighteenRepair.tile3 ++ suffix3))
def tail4 : List Nat := WidthEighteenRepair.tile4 ++ (WidthEighteenRepair.tile4 ++ (WidthEighteenRepair.tile4 ++ suffix4))
def tail5 : List Nat := WidthEighteenRepair.tile5 ++ (WidthEighteenRepair.tile5 ++ (WidthEighteenRepair.tile5 ++ suffix5))
def tail6 : List Nat := WidthEighteenRepair.tile6 ++ (WidthEighteenRepair.tile6 ++ (WidthEighteenRepair.tile6 ++ suffix6))
def tail7 : List Nat := WidthEighteenRepair.tile7 ++ (WidthEighteenRepair.tile7 ++ (WidthEighteenRepair.tile7 ++ suffix7))

theorem selected_tail : Complete7 TwoColumnJoin.s5 tail0 tail1 tail2 tail3 tail4 tail5 tail6 tail7 :=
  RepairedEntry.attach_known_six (RepairedEntry.attach_known_six (RepairedEntry.attach_known_six suffix_complete))

theorem tail_width : tail0.length = 30 := rfl
theorem tail_mass : tail0.sum = 167 := rfl

#print axioms suffix_complete
#print axioms root_mass
#print axioms root_width
#print axioms right_interface
#print axioms suffix7_bounded
#print axioms selected_tail
#print axioms tail_width
#print axioms tail_mass
end N152CarrySeparation.TerminalPrefixProduct.Cap19Suffix
