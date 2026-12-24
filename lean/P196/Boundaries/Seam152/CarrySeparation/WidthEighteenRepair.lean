import P196.Boundaries.Seam152.CarrySeparation.TwoColumnJoin
import P196.Boundaries.Seam152.CarrySeparation.PhaseSevenTwelve
namespace N152CarrySeparation.TerminalPrefixProduct.WidthEighteenRepair
open N152CarrySeparation NeutralEvenBarrier LiteralBridge TerminalPrefixProduct
set_option Elab.async false
set_option maxHeartbeats 4000000
/-! A distinct six-column spatial return at s5, not the previously tried s2.
The exact selected root residue is attained at width 18. -/

private def t1 : State7 := ⟨⟨⟨0,0,8⟩,⟨1,1,0⟩,⟨1,1,4⟩,⟨0,1,0⟩,⟨0,0,8⟩⟩,⟨1,1,0⟩,⟨1,1,8⟩⟩

private def t2 : State7 := ⟨⟨⟨0,0,8⟩,⟨1,1,0⟩,⟨1,1,5⟩,⟨0,1,0⟩,⟨0,0,9⟩⟩,⟨1,1,0⟩,⟨1,0,6⟩⟩

private def t3 : State7 := ⟨⟨⟨0,0,9⟩,⟨1,0,0⟩,⟨1,0,5⟩,⟨1,0,0⟩,⟨0,1,3⟩⟩,⟨1,0,0⟩,⟨0,1,4⟩⟩

private def t4 : State7 := ⟨⟨⟨0,0,0⟩,⟨1,0,0⟩,⟨1,0,9⟩,⟨0,1,0⟩,⟨1,0,2⟩⟩,⟨0,0,0⟩,⟨1,0,1⟩⟩

private def t5 : State7 := ⟨⟨⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,5⟩,⟨1,1,0⟩,⟨1,0,9⟩⟩,⟨0,1,0⟩,⟨0,1,6⟩⟩

private theorem col0 : Column7 TwoColumnJoin.s5 t1 8 16 13 3 8 18 17 7 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

private theorem col1 : Column7 t1 t2 8 16 14 9 9 17 16 15 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

private theorem col2 : Column7 t2 t3 9 17 15 11 2 11 3 10 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

private theorem col3 : Column7 t3 t4 0 9 9 5 12 5 11 5 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

private theorem col4 : Column7 t4 t5 1 1 4 14 9 2 5 7 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

private theorem col5 : Column7 t5 TwoColumnJoin.s5 8 9 9 14 9 9 9 15 := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def tile0 : List Nat := [8,8,9,0,1,8]

def tile1 : List Nat := [16,16,17,9,1,9]

def tile2 : List Nat := [13,14,15,9,4,9]

def tile3 : List Nat := [3,9,11,5,14,14]

def tile4 : List Nat := [8,9,2,12,9,9]

def tile5 : List Nat := [18,17,11,5,2,9]

def tile6 : List Nat := [17,16,3,11,5,9]

def tile7 : List Nat := [7,15,10,5,7,15]

def rest0 (m : Nat) : List Nat := TwoColumnJoin.grow [1,8] [8,9,0,9,10,1,4] m

def rest1 (m : Nat) : List Nat := TwoColumnJoin.grow [9,9] [16,17,9,10,0,2,5] m

def rest2 (m : Nat) : List Nat := TwoColumnJoin.grow [9,9] [13,16,0,1,1,4,10] m

def rest3 (m : Nat) : List Nat := TwoColumnJoin.grow [9,9] [3,11,7,1,2,5,5] m

def rest4 (m : Nat) : List Nat := TwoColumnJoin.grow [9,9] [8,2,15,2,4,10,10] m

def rest5 (m : Nat) : List Nat := TwoColumnJoin.grow [9,9] [18,10,8,8,6,5,2] m

def rest6 (m : Nat) : List Nat := TwoColumnJoin.grow [9,9] [17,1,17,16,12,10,4] m

def rest7 (m : Nat) : List Nat := TwoColumnJoin.grow [9,9] [7,9,9,15,10,4,5] m

def Q0 (n m : Nat) : List Nat := [8,9,0,1,8] ++ TwoColumnJoin.grow tile0 (rest0 m) n

def Q1 (n m : Nat) : List Nat := [12,17,9,1,9] ++ TwoColumnJoin.grow tile1 (rest1 m) n

def Q2 (n m : Nat) : List Nat := [6,15,9,4,9] ++ TwoColumnJoin.grow tile2 (rest2 m) n

def Q3 (n m : Nat) : List Nat := [10,12,5,14,14] ++ TwoColumnJoin.grow tile3 (rest3 m) n

def Q4 (n m : Nat) : List Nat := [2,5,12,9,9] ++ TwoColumnJoin.grow tile4 (rest4 m) n

def Q5 (n m : Nat) : List Nat := [3,7,8,2,9] ++ TwoColumnJoin.grow tile5 (rest5 m) n

def Q6 (n m : Nat) : List Nat := [7,14,16,5,9] ++ TwoColumnJoin.grow tile6 (rest6 m) n

def Q7 (n m : Nat) : List Nat := [8,12,12,12,15] ++ TwoColumnJoin.grow tile7 (rest7 m) n

private theorem loopPath (n m : Nat) : Complete7 TwoColumnJoin.s5 (TwoColumnJoin.grow tile0 (rest0 m) n) (TwoColumnJoin.grow tile1 (rest1 m) n) (TwoColumnJoin.grow tile2 (rest2 m) n) (TwoColumnJoin.grow tile3 (rest3 m) n) (TwoColumnJoin.grow tile4 (rest4 m) n) (TwoColumnJoin.grow tile5 (rest5 m) n) (TwoColumnJoin.grow tile6 (rest6 m) n) (TwoColumnJoin.grow tile7 (rest7 m) n) := by
  induction n with
  | zero => exact TwoColumnJoin.loopPath m
  | succ n ih => exact Complete7.cons col0 (Complete7.cons col1 (Complete7.cons col2 (Complete7.cons col3 (Complete7.cons col4 (Complete7.cons col5 (ih))))))

theorem complete (n m : Nat) : Complete7 (initial7 0 0 0 0) (Q0 n m) (Q1 n m) (Q2 n m) (Q3 n m) (Q4 n m) (Q5 n m) (Q6 n m) (Q7 n m) := by
  rw [← TwoColumnJoin.init_eq]
  exact Complete7.cons TwoColumnJoin.prefixCol0 (Complete7.cons TwoColumnJoin.prefixCol1 (Complete7.cons TwoColumnJoin.prefixCol2 (Complete7.cons TwoColumnJoin.prefixCol3 (Complete7.cons TwoColumnJoin.prefixCol4 (loopPath n m)))))

theorem initial_seven (n m : Nat) : Accept f0 (Q0 n m) (Q1 n m) ∧
    Accept f1 (Q1 n m) (Q2 n m) ∧
    Accept f2 (Q2 n m) (Q3 n m) ∧
    Accept f3 (Q3 n m) (Q4 n m) ∧
    Accept f4 (Q4 n m) (Q5 n m) ∧
    Accept f5 (Q5 n m) (Q6 n m) ∧
    Accept f6 (Q6 n m) (Q7 n m) := by
  apply (seven_literal_iff _ _ _ _ _ _ _ _).mpr
  exact ⟨0,0,0,0,by decide,by decide,by decide,by decide,complete n m⟩

private theorem sum_append (A B : List Nat) : (A++B).sum = A.sum+B.sum := by
  induction A with
  | nil => simp
  | cons a A ih => simp only [List.cons_append,List.sum_cons,ih]; omega
private theorem grow_sum (tile tail : List Nat) (n : Nat) :
    (TwoColumnJoin.grow tile tail n).sum = tile.sum*n+tail.sum := by
  induction n with
  | zero => simp [TwoColumnJoin.grow]
  | succ n ih => rw [TwoColumnJoin.grow,sum_append,ih,Nat.mul_succ]; omega

theorem root_mass (n m : Nat) : (Q0 n m).sum = 67+34*n+9*m := by
  simp [Q0,rest0,tile0,grow_sum]; omega

theorem selected_root_iff (n m : Nat) : (Q0 n m).sum % 9 = 2 ↔ n % 9 = 1 := by
  rw [root_mass]; omega

theorem root_width (n m : Nat) : (Q0 n m).length = 12+6*n+2*m := by
  simp [Q0,rest0,tile0,TwoColumnJoin.grow_length]; omega

private theorem grow_suffix (tile tail S : List Nat) (n : Nat) :
    TwoColumnJoin.grow tile (tail++S) n = TwoColumnJoin.grow tile tail n ++ S := by
  induction n with
  | zero => rfl
  | succ n ih => simp [TwoColumnJoin.grow,ih,List.append_assoc]

def M (n m : Nat) : List Nat := [12,12,15] ++ TwoColumnJoin.grow tile7 (TwoColumnJoin.grow [9,9] [7,9,9,15] m) n

theorem attained (n m : Nat) : Q7 n m = [8,12] ++ M n m ++ [10,4,5] := by
  have h : rest7 m = TwoColumnJoin.grow [9,9] [7,9,9,15] m ++ [10,4,5] := by
    unfold rest7
    change TwoColumnJoin.grow [9,9] ([7,9,9,15]++[10,4,5]) m = _
    rw [grow_suffix]
  unfold Q7 M
  rw [h,grow_suffix]
  simp [List.append_assoc]

private theorem grow_bounded (tile tail : List Nat) (bt : bounded tile) (bT : bounded tail) (n : Nat) :
    bounded (TwoColumnJoin.grow tile tail n) := by
  induction n with
  | zero => exact bT
  | succ n ih =>
    intro x hx
    change x ∈ tile ++ TwoColumnJoin.grow tile tail n at hx
    rcases List.mem_append.mp hx with h|h
    · exact bt x h
    · exact ih x h

theorem M_bounded (n m : Nat) : bounded (M n m) := by
  intro x hx
  unfold M at hx
  rcases List.mem_append.mp hx with h|h
  · simp at h; omega
  · apply grow_bounded _ _ (by intro y hy; simp [tile7] at hy; omega) (grow_bounded _ _ (by intro y hy; simp at hy; omega) (by intro y hy; simp at hy; omega) m) n x h

theorem joined (n m : Nat) : ∃ Q8 Q9 Q10 Q11 Q12,
    Accept f0 (Q0 n m) (Q1 n m) ∧
    Accept f1 (Q1 n m) (Q2 n m) ∧
    Accept f2 (Q2 n m) (Q3 n m) ∧
    Accept f3 (Q3 n m) (Q4 n m) ∧
    Accept f4 (Q4 n m) (Q5 n m) ∧
    Accept f5 (Q5 n m) (Q6 n m) ∧
    Accept f6 (Q6 n m) (Q7 n m) ∧
    Accept f7 (Q7 n m) Q8 ∧ Accept f8 Q8 Q9 ∧ Accept f1 Q9 Q10 ∧
    Accept f10 Q10 Q11 ∧ Accept f1 Q11 Q12 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := initial_seven n m
  obtain ⟨Q8,Q9,Q10,Q11,Q12,h7,h8,h9,h10,h11⟩ := twelve_connected (M n m) (M_bounded n m)
  change Accept f7 ([8,12] ++ M n m ++ [10,4,5]) Q8 at h7
  rw [← attained n m] at h7
  exact ⟨Q8,Q9,Q10,Q11,Q12,a,b,c,d,e,f,g,h7,h8,h9,h10,h11⟩

theorem every_even_width (w : Nat) (hw : 18 ≤ w) (he : w % 2 = 0) :
    ∃ n m : Nat, (Q0 n m).length = w ∧ (Q0 n m).sum % 9 = 2 := by
  refine ⟨1,(w-18)/2,?_,?_⟩
  · rw [root_width]; omega
  · apply (selected_root_iff _ _).mpr; decide

theorem width18_selected : (Q0 1 0).length = 18 ∧ (Q0 1 0).sum = 101 ∧ (Q0 1 0).sum % 9 = 2 := by decide


#print axioms complete

#print axioms initial_seven

#print axioms root_mass

#print axioms selected_root_iff

#print axioms root_width

#print axioms attained

#print axioms M_bounded

#print axioms joined

#print axioms every_even_width

#print axioms width18_selected

end N152CarrySeparation.TerminalPrefixProduct.WidthEighteenRepair
