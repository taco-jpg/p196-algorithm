import P196.W20ScalarT240.Terminal57NineCompleteAlgebra
import P196.W20ScalarT240.Terminal57SixtyFiveRefined

namespace W20ScalarT240.Terminal57NineOne
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row58 (w : Nat) (a : Fin 2) : List Nat :=
  (step 57 [8,9,1,w] a.val).take 4
def row59 (w : Nat) (a b : Fin 2) : List Nat :=
  (step 58 (row58 w a) b.val).take 4
def row60 (w : Nat) (a b c : Fin 2) : List Nat :=
  (step 59 (row59 w a b) c.val).take 4
def row61 (w : Nat) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 w a b c) d.val).take 3

/-- The two cut3 conclusions are projected from the accepted complete profile. -/
theorem old_one (x a c y : Nat)
    (hs : Terminal57NineComplete.Selection x a c y) (hx : x=1) :
    a=0 ∧ c=0 ∧ y=8 := by
  simp only [Terminal57NineComplete.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals simp_all

/-- Source fourth, source cut4, phase59 cut4, phase60 fourth, phase61 third. -/
def Selection (w a c v z : Nat) : Prop :=
  (w,a,c,v,z)∈[
    (0,1,1,8,11),(5,0,1,8,11),
    (1,0,0,9,12),(5,1,0,9,12),
    (3,1,0,9,12),(8,0,0,9,12),
    (3,0,0,17,11),(3,0,1,18,12),
    (7,1,0,17,11),(7,1,1,18,12)]

private def Gate (w : Fin 19) (a b c d : Fin 2) : Prop :=
  (w.val+a.val)/10=0 →
  ((row59 w.val a b).getD 3 0+c.val)/10=0 →
  (row61 w.val a b c d).getD 2 0∈[11,12,16,17] →
  Selection w.val a.val c.val ((row60 w.val a b c).getD 3 0)
    ((row61 w.val a b c d).getD 2 0) ∧
  ((row60 w.val a b c).getD 3 0=9 → d.val=0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (w : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate w a b c d) := by
  unfold Gate Selection
  infer_instance

private theorem finite_gate : ∀ w : Fin 19, ∀ a b c d : Fin 2,
    Gate w a b c d := by
  decide +kernel

theorem certificate (w : Fin 19) (a b c d : Fin 2)
    (first : (w.val+a.val)/10=0)
    (middle : ((row59 w.val a b).getD 3 0+c.val)/10=0)
    (later : (row61 w.val a b c d).getD 2 0∈[11,12,16,17]) :
    Selection w.val a.val c.val ((row60 w.val a b c).getD 3 0)
      ((row61 w.val a b c d).getD 2 0) ∧
    ((row60 w.val a b c).getD 3 0=9 → d.val=0) :=
  finite_gate w a b c d first middle later

theorem selected_values (w a c v z : Nat) (h : Selection w a c v z) :
    w∈[0,1,3,5,7,8] ∧ v∈[8,9,17,18] ∧ (z=11 ∨ z=12) := by
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals decide

theorem dead_of_selection (w a c v z : Nat) (h : Selection w a c v z)
    (entry : (w=3 ∧ a=1) ∨ (w=8 ∧ a=0)) :
    c=0 ∧ v=9 ∧ z=12 := by
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
  all_goals simp_all

private theorem three_dead_rows : ∀ b : Fin 2,
    row59 3 1 b=[15,16,11,9] ∧ row60 3 1 b 0=[11,14,3,9] := by
  decide +kernel
private theorem eight_dead_rows : ∀ b : Fin 2,
    row59 8 0 b=[15,16,11,9] ∧ row60 8 0 b 0=[11,14,3,9] := by
  decide +kernel

theorem dead_rows (w : Nat) (a b c : Fin 2)
    (entry : (w=3 ∧ a.val=1) ∨ (w=8 ∧ a.val=0)) (hc : c.val=0) :
    row59 w a b=[15,16,11,9] ∧ row60 w a b c=[11,14,3,9] := by
  have ec : c=(0 : Fin 2) := Fin.ext hc
  rcases entry with ⟨rfl,ha⟩ | ⟨rfl,ha⟩
  · have ea : a=(1 : Fin 2) := Fin.ext ha
    simpa only [ea,ec] using three_dead_rows b
  · have ea : a=(0 : Fin 2) := Fin.ext ha
    simpa only [ea,ec] using eight_dead_rows b

theorem later_seventeen (v : Nat)
    (h : Terminal57SixtyFive.Selection61 8 12 1 v) : v=17 := by
  simp only [Terminal57SixtyFive.Selection61,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  omega

#print axioms old_one
#print axioms certificate
#print axioms selected_values
#print axioms dead_of_selection
#print axioms dead_rows
#print axioms later_seventeen
end W20ScalarT240.Terminal57NineOne
