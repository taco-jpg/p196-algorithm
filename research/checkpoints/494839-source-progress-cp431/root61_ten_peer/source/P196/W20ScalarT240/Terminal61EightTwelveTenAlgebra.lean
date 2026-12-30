import P196.W20ScalarT240.Terminal61EightFourthAlgebra
import P196.W20ScalarT240.Terminal65SeventeenFourthAlgebra

namespace W20ScalarT240.Terminal61EightTwelveTen
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (x : Nat) (a : Fin 2) : List Nat :=
  (step 61 [7,8,12,10,x] a.val).take 5
def row63 (x : Nat) (a b : Fin 2) : List Nat :=
  (step 62 (row62 x a) b.val).take 5
def row64 (x : Nat) (a b c : Fin 2) : List Nat :=
  (step 63 (row63 x a b) c.val).take 5
def row65 (x : Nat) (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 x a b c) d.val).take 4

def Later (q : List Nat) : Prop :=
  (q.getD 2 0=11 ∧ q.getD 3 0∈[12,13,16,17,18]) ∨
  (q.getD 2 0=12 ∧ 9≤q.getD 3 0)

def Cases (x a c : Nat) : Prop :=
  (x,a,c)∈[(1,0,0),(3,0,1),(3,1,0),(5,1,0),(7,1,1),(8,0,0)]

def Result (x : Nat) (a b c d : Fin 2) : Prop :=
  Cases x a.val c.val ∧
  ((row63 x a b).getD 4 0+c.val)/10=0 ∧
  ((row65 x a b c d)=[5,17,11,12] ∨
    (row65 x a b c d)=[5,17,11,13])

private def Gate (x : Fin 10) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=0 → Later (row65 x.val a b c d) →
    Result x.val a b c d

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Fin 10) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate Later Result Cases
  infer_instance

private theorem checked : ∀ x : Fin 10, ∀ a b c d : Fin 2,
    Gate x a b c d := by
  decide +kernel

theorem certificate (x : Fin 10) (a b c d : Fin 2)
    (entry : (x.val+a.val)/10=0)
    (later : Later (row65 x.val a b c d)) : Result x.val a b c d :=
  checked x a b c d entry later

theorem ten_ports (a c d r : Nat)
    (h : Terminal61EightFourth.Selection 12 10 a c d r) :
    a=0 ∧ r=11+c := by
  simp only [Terminal61EightFourth.Selection,Terminal61EightFourth.Eleven,
    Terminal61EightFourth.TwelveLow,Terminal61EightFourth.TwelveHigh] at h
  omega

theorem ten_second (v : Nat)
    (h : Terminal61EightFourth.SourceEntry 12 ((10+0)/10) v) : v=17 := by
  have e := Terminal61EightFourth.entry_twelve _ _ h
  omega

theorem later_first_cut (z a b c v : Nat)
    (hz : z=11 ∨ z=12) (h : Terminal65Third.Selection 17 z a b c v) : a=1 := by
  simp only [Terminal65Third.Selection] at h
  omega

theorem selected_values (x a c : Nat) (h : Cases x a c) : x∈[1,3,5,7,8] := by
  simp only [Cases,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

#print axioms certificate
#print axioms ten_ports
#print axioms ten_second
#print axioms later_first_cut
#print axioms selected_values
end W20ScalarT240.Terminal61EightTwelveTen
