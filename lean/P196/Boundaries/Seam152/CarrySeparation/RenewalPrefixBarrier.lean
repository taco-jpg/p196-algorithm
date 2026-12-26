import P196.Boundaries.Seam152.CarrySeparation.WidthEighteenRepair

/-! Private renewal obstruction for the attained width/residue family.
The arbitrary suffix is never enumerated: its actual reverse carry is
binary, and each inspected prefix is transported exactly. -/
namespace N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
set_option Elab.async false
set_option maxHeartbeats 4000000

def f12 : Frame := ⟨0,1,0,[0],[2],[],true,true,[1],[3],[],true,true,[],[2]⟩
def f13 : Frame := ⟨0,0,0,[2],[],[2],true,true,[3],[],[2],false,true,[],[4]⟩
def f14 : Frame := ⟨0,0,0,[4],[7],[],true,true,[5],[8],[],true,true,[],[5]⟩
def f15 : Frame := ⟨0,0,1,[5],[],[5],false,true,[6],[],[5],true,true,[3],[]⟩

/-- Prefix calculation with the actual reverse carry of the remaining word. -/
def prefixFrame (f : Frame) (P : List Nat) (b : Nat) : List Nat :=
  List.zipWith (·+·) (digits P f.lowIn)
    ((if exitCarry P.reverse b=0 then f.highLeft0 else f.highLeft1) ++ (digits P.reverse b).reverse)

theorem take_window_prefix (f : Frame) (P T : List Nat) :
    (frameWindow f (P++T)).take P.length = prefixFrame f P (exitCarry T.reverse f.highIn) := by
  unfold frameWindow window prefixFrame
  simp only [List.reverse_append, exit_append, digits_append, List.take_zipWith]
  rw [List.append_assoc (digits P f.lowIn)]
  rw [List.take_append_of_le_length (by simp [digits_length]), List.take_of_length_le (by simp [digits_length])]
  simp only [List.append_assoc]
  rw [← List.append_assoc (if exitCarry P.reverse (exitCarry T.reverse f.highIn) = 0 then f.highLeft0 else f.highLeft1)]
  rw [List.take_append_of_le_length (by simp [digits_length])]
  -- The high prefix can be longer by one; the zip stops at the low length.
  let A := digits P f.lowIn
  let B := (if exitCarry P.reverse (exitCarry T.reverse f.highIn) = 0 then f.highLeft0 else f.highLeft1) ++ (digits P.reverse (exitCarry T.reverse f.highIn)).reverse
  change List.zipWith (·+·) A (B.take P.length) = List.zipWith (·+·) A B
  have ha : A.length = P.length := by simp [A,digits_length]
  have hz : (List.zipWith (·+·) A B).length ≤ P.length := by simp only [List.length_zipWith,ha]; omega
  have hw := @List.take_zipWith Nat Nat Nat (·+·) A B P.length
  rw [List.take_of_length_le hz,List.take_of_length_le (by omega : A.length≤P.length)] at hw
  exact hw.symm

/-- Every literal frame used here emits exactly one extra border cell. -/
def Geometry (f : Frame) : Prop :=
  f.lowHead0.length=1 ∧ f.lowHead1.length=1 ∧
  f.highLeft0.length+f.highRight0.length=1 ∧
  f.highLeft0.length+f.highRight1.length=1 ∧
  f.highLeft1.length+f.highRight0.length=1 ∧
  f.highLeft1.length+f.highRight1.length=1 ∧
  f.targetLeft.length+f.targetRight.length=1

instance (f : Frame) : Decidable (Geometry f) := by unfold Geometry; infer_instance

theorem accepted_length (f : Frame) (Q Z : List Nat) (g : Geometry f)
    (h : Accept f Q Z) : Z.length=Q.length := by
  have hw := congrArg List.length h.2.2.1
  unfold Geometry at g
  rcases g with ⟨a,b,c,d,e,j,k⟩
  unfold frameWindow window at hw
  simp only [List.length_zipWith,List.length_append,List.length_reverse,digits_length] at hw
  split at hw <;> split at hw <;> simp_all <;> omega

/-- Exact prefix transfer through a physical-width-independent literal frame. -/
theorem prefix_transfer (f : Frame) (P T Z U : List Nat) (g : Geometry f)
    (h : Accept f (P++T) Z)
    (hn : f.targetLeft.length+U.length ≤ P.length)
    (hp : (prefixFrame f P (exitCarry T.reverse f.highIn)).take (f.targetLeft.length+U.length) = f.targetLeft++U) :
    ∃ V, Z=U++V := by
  have hw := take_window_prefix f P T
  have hh := congrArg (List.take (f.targetLeft.length+U.length)) hw
  rw [List.take_take, Nat.min_eq_left hn,hp] at hh
  rw [h.2.2.1] at hh
  have hz := accepted_length f (P++T) Z g h
  have hlen : U.length≤Z.length := by simp at hz; omega
  rw [List.append_assoc, List.take_append, List.take_append_of_le_length hlen] at hh
  have he := List.append_cancel_left hh
  exact ⟨Z.drop U.length, by calc
    Z = Z.take U.length ++ Z.drop U.length := (List.take_append_drop _ _).symm
    _ = U ++ Z.drop U.length := by rw [he]⟩

private theorem tail_bit (f : Frame) (P T Z : List Nat) (h : Accept f (P++T) Z)
    (hf : f.highIn≤1) : exitCarry T.reverse f.highIn ≤ 1 :=
  exit_bound T.reverse f.highIn hf (fun x hx => h.1 x (List.mem_append_right _ (List.mem_reverse.mp hx)))

private theorem binary (x : Nat) (h : x≤1) : x=0 ∨ x=1 := by omega

-- The first five steps are fixed by six leading coefficients. The two
-- alternatives at phase 9 are retained and merged at phase 11.
theorem head7 (T Z : List Nat) (h : Accept f7 ([8,12,12,12,15,7]++T) Z) :
    ∃ V, Z=[5,6,6,11]++V := by
  apply prefix_transfer f7 [8,12,12,12,15,7] T Z [5,6,6,11] (by decide) h (by decide)
  rcases binary _ (tail_bit _ _ _ _ h (by decide)) with hb|hb <;> rw [hb] <;> decide

theorem head8 (T Z : List Nat) (h : Accept f8 ([5,6,6,11]++T) Z) :
    ∃ V, Z=[13,11,12,8]++V := by
  apply prefix_transfer f8 [5,6,6,11] T Z [13,11,12,8] (by decide) h (by decide)
  rcases binary _ (tail_bit _ _ _ _ h (by decide)) with hb|hb <;> rw [hb] <;> decide

theorem head9 (T Z : List Nat) (h : Accept f1 ([13,11,12,8]++T) Z) :
    (∃ V, Z=[8,4,5,17]++V) ∨ (∃ V, Z=[8,4,5,18]++V) := by
  rcases binary _ (tail_bit _ _ _ _ h (by decide)) with hb|hb
  · left
    apply prefix_transfer f1 [13,11,12,8] T Z [8,4,5,17] (by decide) h (by decide)
    rw [hb]; decide
  · right
    apply prefix_transfer f1 [13,11,12,8] T Z [8,4,5,18] (by decide) h (by decide)
    rw [hb]; decide

theorem head10 (T Z : List Nat) (a : Nat) (ha : a=17 ∨ a=18)
    (h : Accept f10 ([8,4,5,a]++T) Z) : ∃ b V, (b=13 ∨ b=14) ∧ Z=[14,12,9,b]++V := by
  rcases ha with rfl|rfl
  · refine ⟨13, ?_⟩
    obtain ⟨V,hV⟩ := prefix_transfer f10 [8,4,5,17] T Z [14,12,9,13] (by decide) h (by decide) (by
      rcases binary _ (tail_bit _ _ _ _ h (by decide)) with hb|hb <;> rw [hb] <;> decide)
    exact ⟨V,Or.inl rfl,hV⟩
  · refine ⟨14, ?_⟩
    obtain ⟨V,hV⟩ := prefix_transfer f10 [8,4,5,18] T Z [14,12,9,14] (by decide) h (by decide) (by
      rcases binary _ (tail_bit _ _ _ _ h (by decide)) with hb|hb <;> rw [hb] <;> decide)
    exact ⟨V,Or.inr rfl,hV⟩

theorem head11 (T Z : List Nat) (b : Nat) (hb : b=13 ∨ b=14)
    (h : Accept f1 ([14,12,9,b]++T) Z) : ∃ V, Z=[10,6,0]++V := by
  rcases hb with rfl|rfl
  all_goals
    apply prefix_transfer f1 _ T Z [10,6,0] (by decide) h (by decide)
    rcases binary _ (tail_bit _ _ _ _ h (by decide)) with hb|hb <;> rw [hb] <;> decide

theorem head12 (T Z : List Nat) (h : Accept f12 ([10,6,0]++T) Z) :
    ∃ V, Z=[3,7,6]++V := by
  apply prefix_transfer f12 [10,6,0] T Z [3,7,6] (by decide) h (by decide)
  rcases binary _ (tail_bit _ _ _ _ h (by decide)) with hb|hb <;> rw [hb] <;> decide

theorem head13 (T Z : List Nat) (h : Accept f13 ([3,7,6]++T) Z) :
    ∃ V, Z=[6,14]++V := by
  apply prefix_transfer f13 [3,7,6] T Z [6,14] (by decide) h (by decide)
  rcases binary _ (tail_bit _ _ _ _ h (by decide)) with hb|hb <;> rw [hb] <;> decide

theorem head14 (T Z : List Nat) (h : Accept f14 ([6,14]++T) Z) :
    ∃ V, Z=[13,11]++V := by
  apply prefix_transfer f14 [6,14] T Z [13,11] (by decide) h (by decide)
  rcases binary _ (tail_bit _ _ _ _ h (by decide)) with hb|hb <;> rw [hb] <;> decide

theorem phase15_impossible (T Z : List Nat) : ¬ Accept f15 ([13,11]++T) Z := by
  intro h
  have hw := take_window_prefix f15 [13,11] T
  rw [h.2.2.1] at hw
  have hh := congrArg (List.take 1) hw
  rcases binary _ (tail_bit _ _ _ _ h (by decide)) with hb|hb <;>
    rw [hb] at hh <;> simp [f15,prefixFrame,digits,exitCarry,List.take_take] at hh

/-- The exact six-cell phase-seven prefix cannot support the next nine
literal edges, irrespective of width or of all remaining coefficients. -/
theorem nine_edge_obstruction (T Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 : List Nat)
    (h7 : Accept f7 ([8,12,12,12,15,7]++T) Q8)
    (h8 : Accept f8 Q8 Q9) (h9 : Accept f1 Q9 Q10)
    (h10 : Accept f10 Q10 Q11) (h11 : Accept f1 Q11 Q12)
    (h12 : Accept f12 Q12 Q13) (h13 : Accept f13 Q13 Q14)
    (h14 : Accept f14 Q14 Q15) (h15 : Accept f15 Q15 Q16) : False := by
  obtain ⟨T8,rfl⟩ := head7 _ _ h7
  obtain ⟨T9,rfl⟩ := head8 _ _ h8
  have h10prefix : ∃ a T10, (a=17 ∨ a=18) ∧ Q10=[8,4,5,a]++T10 := by
    rcases head9 _ _ h9 with ⟨T,hT⟩|⟨T,hT⟩
    · exact ⟨17,T,Or.inl rfl,hT⟩
    · exact ⟨18,T,Or.inr rfl,hT⟩
  obtain ⟨a,T10,ha,rfl⟩ := h10prefix
  obtain ⟨b,T11,hb,rfl⟩ := head10 _ _ a ha h10
  obtain ⟨T12,rfl⟩ := head11 _ _ b hb h11
  obtain ⟨T13,rfl⟩ := head12 _ _ h12
  obtain ⟨T14,rfl⟩ := head13 _ _ h13
  obtain ⟨T15,rfl⟩ := head14 _ _ h14
  exact phase15_impossible T15 Q16 h15

/-- Every member with selected root residue necessarily contains the
obstructed prefix; the width parameter and neutral-loop count are unrestricted. -/
theorem selected_family_no_renewal (n m : Nat)
    (hm : (WidthEighteenRepair.Q0 n m).sum % 9 = 2)
    (Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 : List Nat)
    (h7 : Accept f7 (WidthEighteenRepair.Q7 n m) Q8)
    (h8 : Accept f8 Q8 Q9) (h9 : Accept f1 Q9 Q10)
    (h10 : Accept f10 Q10 Q11) (h11 : Accept f1 Q11 Q12)
    (h12 : Accept f12 Q12 Q13) (h13 : Accept f13 Q13 Q14)
    (h14 : Accept f14 Q14 Q15) (h15 : Accept f15 Q15 Q16) : False := by
  have hn := (WidthEighteenRepair.selected_root_iff n m).mp hm
  cases n with
  | zero => omega
  | succ k =>
    let T := [15,10,5,7,15] ++ TwoColumnJoin.grow WidthEighteenRepair.tile7 (WidthEighteenRepair.rest7 m) k
    change Accept f7 ([8,12,12,12,15,7]++T) Q8 at h7
    exact nine_edge_obstruction T Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15 Q16 h7 h8 h9 h10 h11 h12 h13 h14 h15

#print axioms take_window_prefix
#print axioms accepted_length
#print axioms prefix_transfer
#print axioms head7
#print axioms head8
#print axioms head9
#print axioms head10
#print axioms head11
#print axioms head12
#print axioms head13
#print axioms head14
#print axioms phase15_impossible
#print axioms nine_edge_obstruction
#print axioms selected_family_no_renewal

end N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
