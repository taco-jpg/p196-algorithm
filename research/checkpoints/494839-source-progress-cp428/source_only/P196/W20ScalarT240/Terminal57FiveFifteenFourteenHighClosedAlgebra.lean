import P196.W20ScalarT240.Terminal57FiveFifteenTenClosedAlgebra

namespace W20ScalarT240.Terminal57FiveFifteenFourteenHighClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem fixed58 :
    Terminal57FiveHighFifth.row58 15 (14 : Fin 19) (1 : Fin 2)=[16,18,11,11,10] := by
  rfl

theorem high_ports (w x a b c r : Nat)
    (selected : Terminal57FiveNineReturn.SourceSelection w x a b c r)
    (hw : w=15) (hx : x=14) (ha : a=1) : r=15+c := by
  simp only [Terminal57FiveNineReturn.SourceSelection] at selected
  omega

def row59 (u : Fin 19) (b : Fin 2) : List Nat :=
  (step 58 [16,18,11,11,10,u.val] b.val).take 6
def row60 (u : Fin 19) (b c : Fin 2) : List Nat :=
  (step 59 (row59 u b) c.val).take 6
def row61 (u : Fin 19) (b c d : Fin 2) : List Nat :=
  (step 60 (row60 u b c) d.val).take 5

private def Gate (u : Fin 19) (b c d : Fin 2) : Prop :=
  ((row59 u b).getD 5 0+c.val)/10=1 →
  (row61 u b c d).take 4=[7,8,12,16] ∧
    ((7≤(row61 u b c d).getD 4 0 ∧ (row61 u b c d).getD 4 0≤8) ∨
      (row61 u b c d).getD 4 0=16 ∨
      (row61 u b c d).getD 4 0=17)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (u : Fin 19) (b c d : Fin 2) :
    Decidable (Gate u b c d) := by
  unfold Gate
  infer_instance

private theorem checked : ∀ u : Fin 19, ∀ b c d : Fin 2, Gate u b c d := by
  decide +kernel

theorem certificate (u : Fin 19) (b c d : Fin 2)
    (middle : ((row59 u b).getD 5 0+c.val)/10=1) :
    (row61 u b c d).take 4=[7,8,12,16] ∧
      ((7≤(row61 u b c d).getD 4 0 ∧ (row61 u b c d).getD 4 0≤8) ∨
        (row61 u b c d).getD 4 0=16 ∨
        (row61 u b c d).getD 4 0=17) :=
  checked u b c d middle

theorem without_high_pairs (x a : Nat)
    (selected : (x,a)∈[(9,1),(14,0),(14,1)])
    (notHigh : ¬(x=14 ∧ a=1)) : (x,a)∈[(9,1),(14,0)] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at selected ⊢
  omega

#print axioms fixed58
#print axioms high_ports
#print axioms certificate
#print axioms without_high_pairs
end W20ScalarT240.Terminal57FiveFifteenFourteenHighClosed
