import P196.Boundaries.Seam152.CarrySeparation.RepairedEntry

namespace N152CarrySeparation.TerminalPrefixProduct.Cap24Suffix
open N152CarrySeparation NeutralEvenBarrier LiteralBridge TerminalPrefixProduct
set_option Elab.async false
set_option maxHeartbeats 4000000

/- Exact new terminal path. Only the initial Complete7 certificate is new;
   known six-column spatial loops are imported and composed below.
   No later acceptance or temporal return is asserted by this module. -/
private def s1 : State7 := ⟨⟨⟨0,1,7⟩,⟨1,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,9⟩⟩,⟨0,1,0⟩,⟨0,1,0⟩⟩
private def s2 : State7 := ⟨⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,3⟩,⟨0,0,0⟩,⟨0,1,8⟩⟩,⟨1,1,0⟩,⟨1,0,5⟩⟩
private def s3 : State7 := ⟨⟨⟨1,0,1⟩,⟨0,0,0⟩,⟨0,1,4⟩,⟨0,1,0⟩,⟨1,0,5⟩⟩,⟨1,0,0⟩,⟨0,1,8⟩⟩
private def s4 : State7 := ⟨⟨⟨0,1,7⟩,⟨0,1,0⟩,⟨1,1,8⟩,⟨1,1,0⟩,⟨0,0,3⟩⟩,⟨1,0,0⟩,⟨0,1,0⟩⟩
private def s5 : State7 := ⟨⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨1,1,3⟩,⟨1,1,0⟩,⟨0,0,4⟩⟩,⟨0,0,0⟩,⟨1,1,6⟩⟩
private def s6 : State7 := ⟨⟨⟨1,0,7⟩,⟨0,1,0⟩,⟨1,0,6⟩,⟨1,0,0⟩,⟨0,1,2⟩⟩,⟨0,1,0⟩,⟨1,0,1⟩⟩
private def s7 : State7 := ⟨⟨⟨0,0,3⟩,⟨1,0,0⟩,⟨0,1,3⟩,⟨1,0,0⟩,⟨0,1,0⟩⟩,⟨1,0,0⟩,⟨0,1,3⟩⟩
private def s8 : State7 := ⟨⟨⟨0,0,4⟩,⟨0,1,0⟩,⟨1,1,7⟩,⟨1,0,0⟩,⟨0,1,0⟩⟩,⟨1,0,0⟩,⟨0,1,0⟩⟩
private def s9 : State7 := ⟨⟨⟨0,1,6⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,0,0⟩,⟨1,0,5⟩⟩,⟨0,0,0⟩,⟨1,1,2⟩⟩
private def s10 : State7 := ⟨⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,2⟩⟩,⟨0,0,0⟩,⟨1,1,7⟩⟩
private def s11 : State7 := ⟨⟨⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,5⟩⟩,⟨0,0,0⟩,⟨1,1,3⟩⟩
private def s12 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,5⟩,⟨0,0,0⟩,⟨1,1,1⟩⟩,⟨0,0,0⟩,⟨1,0,0⟩⟩
private def s13 : State7 := ⟨⟨⟨0,1,5⟩,⟨0,0,0⟩,⟨1,1,1⟩,⟨0,0,0⟩,⟨1,0,0⟩⟩,⟨0,0,0⟩,⟨0,1,5⟩⟩
private theorem col0 : Column7 TwoColumnJoin.s5 s1 6 14 9 9 9 9 9 9 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col1 : Column7 s1 s2 9 16 13 3 7 17 15 5 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col2 : Column7 s2 s3 11 1 3 7 15 13 7 13 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col3 : Column7 s3 s4 6 8 17 11 3 9 9 17 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col4 : Column7 s4 s5 9 16 12 11 4 7 15 5 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col5 : Column7 s5 s6 17 7 16 10 1 5 11 8 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col6 : Column7 s6 s7 3 11 2 9 9 11 2 4 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col7 : Column7 s7 s8 4 7 16 9 9 9 9 12 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col8 : Column7 s8 s9 5 9 9 7 15 5 11 1 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col9 : Column7 s9 s10 9 15 10 1 2 8 16 9 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col10 : Column7 s10 s11 10 0 1 2 4 6 12 10 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col11 : Column7 s11 s12 1 2 4 5 10 5 10 4 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem col12 : Column7 s12 s13 4 5 10 5 10 2 4 5 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

private theorem finish : End7 s13 := ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

def suffix0 : List Nat := [6,9,11,6,9,17,3,4,5,9,10,1,4]
def suffix1 : List Nat := [14,16,1,8,16,7,11,7,9,15,0,2,5]
def suffix2 : List Nat := [9,13,3,17,12,16,2,16,9,10,1,4,10]
def suffix3 : List Nat := [9,3,7,11,11,10,9,9,7,1,2,5,5]
def suffix4 : List Nat := [9,7,15,3,4,1,9,9,15,2,4,10,10]
def suffix5 : List Nat := [9,17,13,9,7,5,11,9,5,8,6,5,2]
def suffix6 : List Nat := [9,15,7,9,15,11,2,9,11,16,12,10,4]
def suffix7 : List Nat := [9,5,13,17,5,8,4,12,1,9,10,4,5]

theorem suffix_complete : Complete7 TwoColumnJoin.s5 suffix0 suffix1 suffix2 suffix3 suffix4 suffix5 suffix6 suffix7 :=
  Complete7.cons col0 (Complete7.cons col1 (Complete7.cons col2 (Complete7.cons col3 (Complete7.cons col4 (Complete7.cons col5 (Complete7.cons col6 (Complete7.cons col7 (Complete7.cons col8 (Complete7.cons col9 (Complete7.cons col10 (Complete7.cons col11 (Complete7.cons col12 (Complete7.end_ finish)))))))))))))

theorem root_mass : suffix0.sum = 94 := rfl
theorem root_width : suffix0.length = 13 := rfl
theorem right_interface : suffix7 = [9,5,13,17,5,8] ++ [4,12,1,9,10,4,5] := rfl
theorem suffix7_bounded : bounded suffix7 := by
  intro x hx; simp [suffix7] at hx; omega

/- Only iteration of RepairedEntry.attach_known_six. -/
def tail0 (k : Nat) : List Nat := TwoColumnJoin.grow WidthEighteenRepair.tile0 suffix0 k
def tail1 (k : Nat) : List Nat := TwoColumnJoin.grow WidthEighteenRepair.tile1 suffix1 k
def tail2 (k : Nat) : List Nat := TwoColumnJoin.grow WidthEighteenRepair.tile2 suffix2 k
def tail3 (k : Nat) : List Nat := TwoColumnJoin.grow WidthEighteenRepair.tile3 suffix3 k
def tail4 (k : Nat) : List Nat := TwoColumnJoin.grow WidthEighteenRepair.tile4 suffix4 k
def tail5 (k : Nat) : List Nat := TwoColumnJoin.grow WidthEighteenRepair.tile5 suffix5 k
def tail6 (k : Nat) : List Nat := TwoColumnJoin.grow WidthEighteenRepair.tile6 suffix6 k
def tail7 (k : Nat) : List Nat := TwoColumnJoin.grow WidthEighteenRepair.tile7 suffix7 k

theorem looped_complete (k : Nat) : Complete7 TwoColumnJoin.s5 (tail0 k) (tail1 k) (tail2 k) (tail3 k) (tail4 k) (tail5 k) (tail6 k) (tail7 k) := by
  induction k with
  | zero => exact suffix_complete
  | succ k ih => exact RepairedEntry.attach_known_six ih

theorem tail_width (k : Nat) : (tail0 k).length = 13 + 6*k := by
  simp [tail0,TwoColumnJoin.grow_length,WidthEighteenRepair.tile0,suffix0]; omega

theorem tail_mass (k : Nat) : (tail0 k).sum = 94 + 34*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 8 + (8 + (9 + (0 + (1 + (8 + (tail0 k).sum))))) = _
    omega

theorem tail7_bounded (k : Nat) : bounded (tail7 k) := by
  induction k with
  | zero => exact suffix7_bounded
  | succ k ih =>
    intro x hx
    change x ∈ WidthEighteenRepair.tile7 ++ tail7 k at hx
    rcases List.mem_append.mp hx with hx|hx
    · simp [WidthEighteenRepair.tile7] at hx; omega
    · exact ih x hx

#print axioms suffix_complete
#print axioms root_mass
#print axioms root_width
#print axioms right_interface
#print axioms suffix7_bounded
#print axioms looped_complete
#print axioms tail_width
#print axioms tail_mass
#print axioms tail7_bounded
end N152CarrySeparation.TerminalPrefixProduct.Cap24Suffix
