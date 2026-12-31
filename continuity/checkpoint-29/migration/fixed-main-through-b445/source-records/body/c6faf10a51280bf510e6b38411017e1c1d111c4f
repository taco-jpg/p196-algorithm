import P196.W20ScalarT240.Terminal73TenSixthIncomingAlgebra

namespace W20ScalarT240.Terminal72FourSeventhPreimage
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def sixth73 (p c : Nat) : Nat := p%10+4+(p+c)/10

theorem image72 (p c : Nat) (hp : p≤18) (hc : c≤1) :
    (step 72 [7,13,8,16,15,4,p] c).getD 5 0=sixth73 p c := by
  change p%10+(4+(p+c)/10)%10=p%10+4+(p+c)/10
  have quotient : (p+c)/10≤1 := by omega
  omega

theorem sixth73_upper (p c : Nat) (hp : p≤18) (hc : c≤1) :
    sixth73 p c≤14 := by
  unfold sixth73
  have quotient : (p+c)/10≤1 := by omega
  omega

def RefinedIncomingPort (x u v w r a c d : Nat) : Prop :=
  ((((x=10 ∧ a=0 ∧ u=1) ∨ (x=14 ∧ a=1 ∧ u=10)) ∧
      v=3 ∧ c=1 ∧ w=8 ∧ r=9)) ∨
  (x=12 ∧ a=1 ∧ u=6 ∧ v=8 ∧ w=17+c ∧ r=9+c) ∨
  (x=10 ∧ a=1 ∧ u=2 ∧ v=4 ∧ c=0 ∧ w=9 ∧ r=10+d) ∨
  (x=13 ∧ a=0 ∧ u=7 ∧ v=9 ∧ c=0 ∧ w=9 ∧ r=10+d)

theorem refine_incoming (x u v w r a c d : Nat)
    (old : Terminal73TenSixthIncoming.IncomingPort x u v w r a c d)
    (upper : x≤14) : RefinedIncomingPort x u v w r a c d := by
  unfold Terminal73TenSixthIncoming.IncomingPort at old
  unfold RefinedIncomingPort
  rcases old with first | second | third | fourth
  · exact Or.inl first
  · rcases second with ⟨branches,hv,hw,hr⟩
    rcases branches with low | high
    · exact Or.inr (Or.inl ⟨low.1,low.2.1,low.2.2,hv,hw,hr⟩)
    · have hx : x=17 := high.1
      omega
  · rcases third with ⟨branches,hv,hc,hw,hr⟩
    rcases branches with low | high
    · exact Or.inr (Or.inr (Or.inl ⟨low.1,low.2.1,low.2.2,hv,hc,hw,hr⟩))
    · have hx : x=15 := high.1
      omega
  · rcases fourth with ⟨branches,hv,hc,hw,hr⟩
    rcases branches with low | high
    · exact Or.inr (Or.inr (Or.inr ⟨low.1,low.2.1,low.2.2,hv,hc,hw,hr⟩))
    · have hx : x=17 := high.1
      omega

theorem source_values (x u v w r a c d : Nat)
    (selected : RefinedIncomingPort x u v w r a c d) :
    x∈[10,12,13,14] := by
  unfold RefinedIncomingPort at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

def PreimagePort (p c x : Nat) : Prop :=
  (x=10 ∧ (p=6 ∨ p=15)) ∨
  (x=12 ∧ (p=8 ∨ p=17)) ∨
  (x=13 ∧ ((p=9 ∧ c=0) ∨ p=18)) ∨
  (x=14 ∧ p=9 ∧ c=1)

theorem preimage_certificate : ∀ (p : Fin 19) (c : Fin 2),
    sixth73 p.val c.val∈[10,12,13,14] →
    PreimagePort p.val c.val (sixth73 p.val c.val) := by
  unfold PreimagePort
  decide +kernel

theorem preimage_values (p c x : Nat) (selected : PreimagePort p c x) :
    p∈[6,8,9,15,17,18] := by
  unfold PreimagePort at selected
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

#print axioms image72
#print axioms sixth73_upper
#print axioms refine_incoming
#print axioms source_values
#print axioms preimage_certificate
#print axioms preimage_values
end W20ScalarT240.Terminal72FourSeventhPreimage
