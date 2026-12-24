import P196.Boundaries.Seam152.CarrySeparation.AlternateEntry
import P196.Boundaries.Seam152.CarrySeparation.WidthEighteenRepair

namespace N152CarrySeparation.TerminalPrefixProduct.RepairedEntry
open N152CarrySeparation NeutralEvenBarrier LiteralBridge TerminalPrefixProduct
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- New actual terminal path to the repaired right interface. -/
private def r1 : State7 := ⟨⟨⟨0,1,7⟩,⟨1,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,9⟩⟩,⟨0,1,0⟩,⟨0,1,0⟩⟩
private def r2 : State7 := ⟨⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨1,1,4⟩,⟨0,1,0⟩,⟨0,0,8⟩⟩,⟨1,1,0⟩,⟨1,1,8⟩⟩
private def r3 : State7 := ⟨⟨⟨1,0,8⟩,⟨0,1,0⟩,⟨1,0,8⟩,⟨1,1,0⟩,⟨0,0,7⟩⟩,⟨1,1,0⟩,⟨1,0,2⟩⟩
private def r4 : State7 := ⟨⟨⟨0,0,2⟩,⟨1,0,0⟩,⟨0,1,3⟩,⟨1,1,0⟩,⟨0,0,4⟩⟩,⟨1,1,0⟩,⟨0,0,4⟩⟩
private def r5 : State7 := ⟨⟨⟨0,0,2⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨0,1,6⟩⟩,⟨1,1,0⟩,⟨0,0,0⟩⟩
private def r6 : State7 := ⟨⟨⟨0,1,7⟩,⟨0,0,0⟩,⟨1,1,7⟩,⟨0,1,0⟩,⟨1,0,4⟩⟩,⟨1,0,0⟩,⟨0,1,2⟩⟩
private def r7 : State7 := ⟨⟨⟨1,0,1⟩,⟨0,0,0⟩,⟨1,0,6⟩,⟨1,1,0⟩,⟨1,0,9⟩⟩,⟨0,1,0⟩,⟨1,0,0⟩⟩
private def r8 : State7 := ⟨⟨⟨1,0,9⟩,⟨0,1,0⟩,⟨0,1,4⟩,⟨1,0,0⟩,⟨0,1,2⟩⟩,⟨1,0,0⟩,⟨0,1,3⟩⟩
private def r9 : State7 := ⟨⟨⟨0,0,6⟩,⟨1,1,0⟩,⟨1,0,3⟩,⟨0,0,0⟩,⟨1,1,6⟩⟩,⟨0,1,0⟩,⟨1,0,6⟩⟩
private def r10 : State7 := ⟨⟨⟨0,0,5⟩,⟨1,0,0⟩,⟨0,1,4⟩,⟨0,0,0⟩,⟨1,1,5⟩⟩,⟨1,1,0⟩,⟨0,0,3⟩⟩
private def r11 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,0,0⟩,⟨1,1,4⟩,⟨0,0,0⟩,⟨1,1,5⟩⟩,⟨1,0,0⟩,⟨0,1,2⟩⟩
private def r12 : State7 := ⟨⟨⟨0,1,5⟩,⟨0,0,0⟩,⟨1,1,1⟩,⟨0,0,0⟩,⟨1,0,0⟩⟩,⟨0,0,0⟩,⟨1,1,4⟩⟩
private theorem rc0 : Column7 TwoColumnJoin.s5 r1 6 14 9 9 9 9 9 9 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem rc1 : Column7 r1 r2 9 16 13 3 8 18 17 7 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem rc2 : Column7 r2 r3 18 8 18 13 7 15 12 11 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem rc3 : Column7 r3 r4 2 11 2 11 4 11 4 7 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem rc4 : Column7 r4 r5 2 4 9 12 5 9 0 4 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem rc5 : Column7 r5 r6 6 8 16 6 14 10 1 1 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem rc6 : Column7 r6 r7 11 8 16 14 9 4 10 2 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem rc7 : Column7 r7 r8 9 1 3 10 1 11 2 3 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem rc8 : Column7 r8 r9 6 16 13 7 15 7 16 9 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem rc9 : Column7 r9 r10 5 11 3 7 14 11 3 10 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem rc10 : Column7 r10 r11 1 6 13 7 14 10 1 4 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem rc11 : Column7 r11 r12 4 5 10 5 10 6 13 5 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

private theorem finish : End7 r12 := ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

def suffix0 : List Nat := [6,9,18,2,2,6,11,9,6,5,1,4]
def suffix1 : List Nat := [14,16,8,11,4,8,8,1,16,11,6,5]
def suffix2 : List Nat := [9,13,18,2,9,16,16,3,13,3,13,10]
def suffix3 : List Nat := [9,3,13,11,12,6,14,10,7,7,7,5]
def suffix4 : List Nat := [9,8,7,4,5,14,9,1,15,14,14,10]
def suffix5 : List Nat := [9,18,15,11,9,10,4,11,7,11,10,6]
def suffix6 : List Nat := [9,17,12,4,0,1,10,2,16,3,1,13]
def suffix7 : List Nat := [9,7,11,7,4,1,2,3,9,10,4,5]

theorem repaired_suffix : Complete7 TwoColumnJoin.s5 suffix0 suffix1 suffix2 suffix3 suffix4 suffix5 suffix6 suffix7 :=
  Complete7.cons rc0 (Complete7.cons rc1 (Complete7.cons rc2 (Complete7.cons rc3 (Complete7.cons rc4 (Complete7.cons rc5 (Complete7.cons rc6 (Complete7.cons rc7 (Complete7.cons rc8 (Complete7.cons rc9 (Complete7.cons rc10 (Complete7.cons rc11 (Complete7.end_ finish))))))))))))

/- Existing six-column loop data; only its composition with this new suffix is used. -/
private def w1 : State7 := ⟨⟨⟨0,0,8⟩,⟨1,1,0⟩,⟨1,1,4⟩,⟨0,1,0⟩,⟨0,0,8⟩⟩,⟨1,1,0⟩,⟨1,1,8⟩⟩
private def w2 : State7 := ⟨⟨⟨0,0,8⟩,⟨1,1,0⟩,⟨1,1,5⟩,⟨0,1,0⟩,⟨0,0,9⟩⟩,⟨1,1,0⟩,⟨1,0,6⟩⟩
private def w3 : State7 := ⟨⟨⟨0,0,9⟩,⟨1,0,0⟩,⟨1,0,5⟩,⟨1,0,0⟩,⟨0,1,3⟩⟩,⟨1,0,0⟩,⟨0,1,4⟩⟩
private def w4 : State7 := ⟨⟨⟨0,0,0⟩,⟨1,0,0⟩,⟨1,0,9⟩,⟨0,1,0⟩,⟨1,0,2⟩⟩,⟨0,0,0⟩,⟨1,0,1⟩⟩
private def w5 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,5⟩,⟨1,1,0⟩,⟨1,0,9⟩⟩,⟨0,1,0⟩,⟨0,1,6⟩⟩
private theorem wc0 : Column7 TwoColumnJoin.s5 w1 8 16 13 3 8 18 17 7 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem wc1 : Column7 w1 w2 8 16 14 9 9 17 16 15 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem wc2 : Column7 w2 w3 9 17 15 11 2 11 3 10 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem wc3 : Column7 w3 w4 0 9 9 5 12 5 11 5 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem wc4 : Column7 w4 w5 1 1 4 14 9 2 5 7 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem wc5 : Column7 w5 TwoColumnJoin.s5 8 9 9 14 9 9 9 15 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem attach_known_six {A B C D E F G H : List Nat}
    (tail : Complete7 TwoColumnJoin.s5 A B C D E F G H) :
    Complete7 TwoColumnJoin.s5
      (WidthEighteenRepair.tile0++A) (WidthEighteenRepair.tile1++B)
      (WidthEighteenRepair.tile2++C) (WidthEighteenRepair.tile3++D)
      (WidthEighteenRepair.tile4++E) (WidthEighteenRepair.tile5++F)
      (WidthEighteenRepair.tile6++G) (WidthEighteenRepair.tile7++H) :=
  Complete7.cons wc0 (Complete7.cons wc1 (Complete7.cons wc2 (Complete7.cons wc3 (Complete7.cons wc4 (Complete7.cons wc5 (tail))))))

private def neutral : State7 := ⟨⟨⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨1,0,9⟩⟩,⟨0,1,0⟩,⟨0,1,0⟩⟩
private theorem nc0 : Column7 TwoColumnJoin.s5 neutral 1 9 9 9 9 9 9 9 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
private theorem nc1 : Column7 neutral TwoColumnJoin.s5 8 9 9 9 9 9 9 9 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def rest0 (n : Nat) := TwoColumnJoin.grow [1,8] (WidthEighteenRepair.tile0++suffix0) n
def rest1 (n : Nat) := TwoColumnJoin.grow [9,9] (WidthEighteenRepair.tile1++suffix1) n
def rest2 (n : Nat) := TwoColumnJoin.grow [9,9] (WidthEighteenRepair.tile2++suffix2) n
def rest3 (n : Nat) := TwoColumnJoin.grow [9,9] (WidthEighteenRepair.tile3++suffix3) n
def rest4 (n : Nat) := TwoColumnJoin.grow [9,9] (WidthEighteenRepair.tile4++suffix4) n
def rest5 (n : Nat) := TwoColumnJoin.grow [9,9] (WidthEighteenRepair.tile5++suffix5) n
def rest6 (n : Nat) := TwoColumnJoin.grow [9,9] (WidthEighteenRepair.tile6++suffix6) n
def rest7 (n : Nat) := TwoColumnJoin.grow [9,9] (WidthEighteenRepair.tile7++suffix7) n

theorem tail_complete (n : Nat) : Complete7 TwoColumnJoin.s5 (rest0 n) (rest1 n) (rest2 n) (rest3 n) (rest4 n) (rest5 n) (rest6 n) (rest7 n) := by
  induction n with
  | zero => exact attach_known_six repaired_suffix
  | succ n ih => exact Complete7.cons nc0 (Complete7.cons nc1 ih)

def Q0 (n : Nat) := [8,3,1,4,8,9,0,1,8] ++ rest0 n
def Q1 (n : Nat) := [12,11,4,5,12,17,9,1,9] ++ rest1 n
def Q2 (n : Nat) := [6,3,9,11,5,15,9,4,9] ++ rest2 n
def Q3 (n : Nat) := [10,9,13,1,7,11,5,14,14] ++ rest3 n
def Q4 (n : Nat) := [2,0,7,3,15,2,12,9,9] ++ rest4 n
def Q5 (n : Nat) := [3,2,7,10,9,8,5,2,9] ++ rest5 n
def Q6 (n : Nat) := [7,4,15,0,9,17,10,5,9] ++ rest6 n
def Q7 (n : Nat) := [8,11,10,6,10,7,9,6,15] ++ rest7 n

theorem complete (n : Nat) : Complete7 (initial7 0 0 0 0) (Q0 n) (Q1 n) (Q2 n) (Q3 n) (Q4 n) (Q5 n) (Q6 n) (Q7 n) :=
  Complete7.cons AlternateEntry.col0 (Complete7.cons AlternateEntry.col1 (Complete7.cons AlternateEntry.col2 (Complete7.cons AlternateEntry.col3 (Complete7.cons AlternateEntry.col4 (Complete7.cons AlternateEntry.col5 (Complete7.cons AlternateEntry.col6 (Complete7.cons AlternateEntry.col7 (Complete7.cons AlternateEntry.col8 (tail_complete n)))))))))

theorem initial_seven (n : Nat) : Accept f0 (Q0 n) (Q1 n) ∧
    Accept f1 (Q1 n) (Q2 n) ∧ Accept f2 (Q2 n) (Q3 n) ∧
    Accept f3 (Q3 n) (Q4 n) ∧ Accept f4 (Q4 n) (Q5 n) ∧
    Accept f5 (Q5 n) (Q6 n) ∧ Accept f6 (Q6 n) (Q7 n) := by
  apply (seven_literal_iff _ _ _ _ _ _ _ _).mpr
  exact ⟨0,0,0,0,by decide,by decide,by decide,by decide,complete n⟩

theorem root_width (n : Nat) : (Q0 n).length=27+2*n := by
  simp [Q0,rest0,WidthEighteenRepair.tile0,suffix0,TwoColumnJoin.grow_length]; omega

private theorem sum_append (A B : List Nat) : (A++B).sum=A.sum+B.sum := by
  induction A with
  | nil => simp
  | cons a A ih => simp only [List.cons_append,List.sum_cons,ih]; omega

private theorem grow_sum (tile tail : List Nat) (n : Nat) :
    (TwoColumnJoin.grow tile tail n).sum = tile.sum*n+tail.sum := by
  induction n with
  | zero => simp [TwoColumnJoin.grow]
  | succ n ih => simp [TwoColumnJoin.grow,sum_append,ih,Nat.mul_succ]; omega

theorem root_mass (n : Nat) : (Q0 n).sum=155+9*n := by
  simp [Q0,rest0,WidthEighteenRepair.tile0,suffix0,grow_sum]; omega

theorem selected_root (n : Nat) : (Q0 n).sum%9=2 := by
  rw [root_mass]; omega

theorem width27_selected : (Q0 0).length=27 ∧ (Q0 0).sum=155 ∧ (Q0 0).sum%9=2 := by
  exact ⟨root_width 0,root_mass 0,selected_root 0⟩

theorem Q7_bounded (n : Nat) : bounded (Q7 n) := by
  have h : bounded (rest7 n) := by
    induction n with
    | zero => intro x hx; simp [rest7,TwoColumnJoin.grow,WidthEighteenRepair.tile7,suffix7] at hx; omega
    | succ n ih =>
      intro x hx
      change x ∈ 9::9::rest7 n at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|rfl|hx
      · decide
      · decide
      · exact ih x hx
  intro x hx
  unfold Q7 at hx
  rcases List.mem_append.mp hx with hx|hx
  · simp at hx; omega
  · exact h x hx

#print axioms repaired_suffix
#print axioms attach_known_six
#print axioms tail_complete
#print axioms complete
#print axioms initial_seven
#print axioms root_width
#print axioms root_mass
#print axioms selected_root
#print axioms width27_selected
#print axioms Q7_bounded
end N152CarrySeparation.TerminalPrefixProduct.RepairedEntry
