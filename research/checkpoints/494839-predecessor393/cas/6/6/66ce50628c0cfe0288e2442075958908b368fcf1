import P196.W20ScalarT240.Terminal49FiveTwoActual
import P196.W20ScalarT240.Terminal53TwoFourthLateActual

namespace W20ScalarT240.Terminal49FiveTwoLate
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Selection (y z r : Nat) : Prop :=
  (y=4 ∧ z=3 ∧ r=2) ∨
  (y=4 ∧ z=4 ∧ r∈[4,6,7]) ∨
  (y=4 ∧ z=8 ∧ r∈[2,4]) ∨
  (y=4 ∧ z=9 ∧ r=6) ∨
  (y=8 ∧ z=13 ∧ r=2) ∨
  (y=8 ∧ z=14 ∧ r=4) ∨
  (y=8 ∧ z=18 ∧ r∈[2,4]) ∨
  (y=9 ∧ z=0 ∧ r=9) ∨
  (y=9 ∧ z=4 ∧ r=9)

theorem refine_selection (y z r : Nat)
    (old : Terminal49FiveTwo.Selection y z r) (late : r∉[3,8]) :
    Selection y z r := by
  unfold Terminal49FiveTwo.Selection at old
  rcases old with ⟨rfl,rfl,v⟩ | ⟨rfl,rfl,v⟩ | ⟨rfl,rfl,v⟩ | ⟨rfl,rfl,v⟩ | ⟨rfl,rfl,v⟩ | ⟨rfl,rfl,v⟩ | ⟨rfl,rfl,v⟩ | ⟨rfl,rfl,v⟩ | ⟨rfl,rfl,v⟩
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false] at v late
    simp [Selection] <;> omega

/-- Both complete profiles use the identical original rows and base. -/
def JoinedProfile (rows : List (List Nat)) (base : Nat)
    (y z : Fin 19) (a b c d e f g h : Fin 2) : Prop :=
  Terminal49FiveTwo.ActualProfile rows base y z a b c d e f g h ∧
  (∃ x : Fin 19, ∃ i j k l : Fin 2,
    Terminal53TwoFourth.ActualProfile rows base x i j k l ∧ x.val∉[3,8]) ∧
  Selection y.val z.val ((rows.getD (base+53) []).getD 3 0)

theorem caps_phase49_five_late_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hthird : (rows.getD (base+49) []).getD 2 0=5) :
    ∃ y z : Fin 19, ∃ a b c d e f g h : Fin 2,
      JoinedProfile rows base y z a b c d e f g h := by
  obtain ⟨y,z,a,b,c,d,e,f,g,h,prior⟩ :=
    Terminal49FiveTwo.caps_phase49_five_two_profile width rows hc base hb hthird
  obtain ⟨x,i,j,k,l,later,bad⟩ :=
    Terminal53TwoFourthLate.caps_phase53_two_fourth_late_profile
      width rows hc base hb prior.entry53
  have excludes : (rows.getD (base+53) []).getD 3 0∉[3,8] := by
    simpa only [later.xval] using bad
  exact ⟨y,z,a,b,c,d,e,f,g,h,prior,⟨x,i,j,k,l,later,bad⟩,
    refine_selection _ _ _ prior.selected excludes⟩

theorem caps_phase49_five_refined_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hthird : (rows.getD (base+49) []).getD 2 0=5) :
    Selection ((rows.getD (base+49) []).getD 3 0)
      ((rows.getD (base+49) []).getD 4 0)
      ((rows.getD (base+53) []).getD 3 0) := by
  obtain ⟨y,z,a,b,c,d,e,f,g,h,p⟩ :=
    caps_phase49_five_late_profile width rows hc base hb hthird
  simpa only [p.1.prior.prior.yval,p.1.zval] using p.2.2

theorem caps_phase49_five_refined_fourth53
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hthird : (rows.getD (base+49) []).getD 2 0=5) :
    (rows.getD (base+53) []).getD 3 0∈[2,4,6,7,9] := by
  have h := caps_phase49_five_refined_selection width rows hc base hb hthird
  unfold Selection at h
  rcases h with ⟨_,_,v⟩ | ⟨_,_,v⟩ | ⟨_,_,v⟩ | ⟨_,_,v⟩ | ⟨_,_,v⟩ | ⟨_,_,v⟩ | ⟨_,_,v⟩ | ⟨_,_,v⟩ | ⟨_,_,v⟩
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false] at v ⊢
    omega

#print axioms refine_selection
#print axioms caps_phase49_five_late_profile
#print axioms caps_phase49_five_refined_selection
#print axioms caps_phase49_five_refined_fourth53
end W20ScalarT240.Terminal49FiveTwoLate
