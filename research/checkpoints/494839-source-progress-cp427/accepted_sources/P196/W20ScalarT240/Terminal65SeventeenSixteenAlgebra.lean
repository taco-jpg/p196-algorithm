import P196.W20ScalarT240.Terminal65SeventeenFourthAlgebra
import P196.W20ScalarT240.Terminal65ThirdAlgebra

namespace W20ScalarT240.Terminal65SeventeenSixteen
open Terminal65SeventeenFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def Source (w a c z : Nat) : Prop :=
  c=1 ∧ (w,a,z)∈[(2,0,1),(2,1,3),(3,0,5),(3,1,7),
    (6,1,1),(7,0,3),(7,1,5),(8,0,7)]

private instance (w a c z : Nat) : Decidable (Source w a c z) := by
  unfold Source
  infer_instance

private def Gate (w : Fin 19) (a b c d : Fin 2) : Prop :=
  (w.val+a.val)/10=0 →
  ((row67 16 w a b).getD 3 0+c.val)/10=1 →
  (row69 16 w a b c d).getD 2 0∈[1,3,5,7] →
  Source w.val a.val c.val ((row69 16 w a b c d).getD 2 0)

private noncomputable instance (w : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate w a b c d) := by
  unfold Gate
  infer_instance

private theorem checked : ∀ w : Fin 19, ∀ a b c d : Fin 2,
    Gate w a b c d := by
  decide +kernel

theorem certificate (w : Fin 19) (a b c d : Fin 2)
    (first : (w.val+a.val)/10=0)
    (last : ((row67 16 w a b).getD 3 0+c.val)/10=1)
    (future : (row69 16 w a b c d).getD 2 0∈[1,3,5,7]) :
    Source w.val a.val c.val ((row69 16 w a b c d).getD 2 0) :=
  checked w a b c d first last future

theorem selected_values (w a c z : Nat) (h : Source w a c z) :
    w∈[2,3,6,7,8] := by
  simp only [Source,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h.2 with h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨rfl,rfl,rfl⟩
  all_goals simp

theorem selected_eight (w a c z : Nat) (h : Source w a c z) (hw : w=8) :
    a=0 ∧ c=1 ∧ z=7 := by
  simp only [Source,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

theorem selected_sixteen (y z a b c v : Nat)
    (h : Terminal65Third.Selection y z a b c v) (hy : y=17) (hz : z=16) :
    a=0 ∧ c=1 ∧ v=10 := by
  subst y
  subst z
  simpa [Terminal65Third.Selection] using h

theorem selected_second (y a b c v : Nat)
    (h : Terminal65Third.Selection y 16 a b c v) : y=17 := by
  simp only [Terminal65Third.Selection] at h
  omega

#print axioms certificate
#print axioms selected_values
#print axioms selected_eight
#print axioms selected_sixteen
#print axioms selected_second
end W20ScalarT240.Terminal65SeventeenSixteen
