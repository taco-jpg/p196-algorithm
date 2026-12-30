import P196.W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenIncomingAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenTenth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def tenth53 (v : Nat) : Nat := (v+1)%10+9
def tenth54 (z a : Nat) : Nat := z%10+(z+a)%10
def tenth55 (t b : Nat) : Nat := (t+1)%10+(16+(t+b)/10)%10

theorem tenth54_image (z a : Nat) :
    ((step 53 [12,10,5,6,7,6,4,10,7,z] a).take 10).getD 9 0=
      tenth54 z a := by
  rfl

theorem tenth55_image (t b : Nat) :
    ((step 54 [5,1,11,12,14,12,9,0,16,t] b).take 10).getD 9 0=
      tenth55 t b := by
  rfl

def SourcePorts (v z a B p c : Nat) : Prop :=
  z=10+v ∧
    (v,a)∈[(1,0),(1,1),(2,0),(2,1),(3,0),(3,1),(4,0),
      (5,1),(6,0),(6,1),(7,0),(7,1),(8,0),(8,1)] ∧
    ((v≤4 ∧ B=0 ∧ p=2*v+a+7) ∨
      (5≤v ∧ B=1 ∧ p=2*v+a-2)) ∧
    (p=9 → c=1)

private def Gate (v : Fin 10) (a b c : Fin 2) : Prop :=
  let z := tenth53 v.val
  let t := tenth54 z a.val
  let p := tenth55 t b.val
  (z+a.val)/10=1 →
    (p+c.val)/10=1 →
    SourcePorts v.val z a.val ((t+b.val)/10) p c.val

private noncomputable instance (v : Fin 10) (a b c : Fin 2) :
    Decidable (Gate v a b c) := by
  unfold Gate SourcePorts
  infer_instance

private theorem checked : ∀ (v : Fin 10) (a b c : Fin 2), Gate v a b c := by
  decide +kernel

theorem source_ports (v : Fin 10) (a b c : Fin 2)
    (z t p : Nat)
    (hz : z=tenth53 v.val) (ht : t=tenth54 z a.val)
    (hp : p=tenth55 t b.val)
    (first : (z+a.val)/10=1) (third : (p+c.val)/10=1) :
    SourcePorts v.val z a.val ((t+b.val)/10) p c.val := by
  subst z t p
  exact checked v a b c first third

theorem source_values (v z a B p c : Nat)
    (h : SourcePorts v z a B p c) :
    v∈[1,2,3,4,5,6,7,8] ∧ z∈[11,12,13,14,15,16,17,18] ∧
      p∈[9,10,11,12,13,14,15] := by
  simp only [SourcePorts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem source_fourteen (v z a B p c : Nat)
    (h : SourcePorts v z a B p c) (hz : z=14) : a=0 := by
  simp only [SourcePorts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

theorem source_fifteen (v z a B p c : Nat)
    (h : SourcePorts v z a B p c) (hz : z=15) : a=1 := by
  simp only [SourcePorts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

theorem omitted_fifteen_counterexample :
    tenth53 5=15 ∧ tenth54 15 1=11 ∧ tenth55 11 0=9 ∧
      (15+1)/10=1 ∧ (9+1)/10=1 := by
  decide +kernel

theorem source_nine (v z a B p c : Nat)
    (h : SourcePorts v z a B p c) (hp : p=9) : c=1 :=
  h.2.2.2 hp

#print axioms tenth54_image
#print axioms tenth55_image
#print axioms source_ports
#print axioms source_values
#print axioms source_fourteen
#print axioms source_fifteen
#print axioms omitted_fifteen_counterexample
#print axioms source_nine

end W20ScalarT240.Terminal56SixSixteenSixteenTwoSevenTenth
