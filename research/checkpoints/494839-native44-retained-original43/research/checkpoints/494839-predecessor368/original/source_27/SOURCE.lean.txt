import P196.W20ScalarT240.Terminal13NineNineReturnAlgebra

namespace W20ScalarT240.Terminal13NineNineSix
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def return32 (t : Fin 4) (g : Fin 2) : List Nat :=
  (step 31 [8,10,9,15,8,10,8,6+t.val] g.val).take 8
def return33 (t : Fin 4) (g h : Fin 2) : List Nat :=
  (step 32 (return32 t g) h.val).take 7

private def ReturnGate (t : Fin 4) (g h : Fin 2) : Prop :=
  (6+t.val+g.val)/10=0 →
  (return33 t g h).getD 6 0=14 →
  t.val=1 ∧ g.val=1 ∧
    return32 t g=[18,1,0,11,18,0,17,15] ∧
    return33 t g h=[10,1,2,11,9,8,14]

private noncomputable instance (t : Fin 4) (g h : Fin 2) :
    Decidable (ReturnGate t g h) := by
  unfold ReturnGate
  infer_instance

private theorem return_checked : ∀ (t : Fin 4) (g h : Fin 2),
    ReturnGate t g h := by decide +kernel

theorem return_certificate (t : Fin 4) (g h : Fin 2)
    (gate31 : (6+t.val+g.val)/10=0)
    (value33 : (return33 t g h).getD 6 0=14) :
    t.val=1 ∧ g.val=1 ∧
      return32 t g=[18,1,0,11,18,0,17,15] ∧
      return33 t g h=[10,1,2,11,9,8,14] :=
  return_checked t g h gate31 value33

def zero31 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 30 [15,4,5,9,18,10,16,0,x.val] a.val).take 9

private def ZeroFirst (x : Fin 19) (a : Fin 2) : Prop :=
  (zero31 x a).take 8=[8,10,9,15,8,10,8,7] ∧
  (zero31 x a).getD 8 0≤10

private noncomputable instance (x : Fin 19) (a : Fin 2) :
    Decidable (ZeroFirst x a) := by
  unfold ZeroFirst
  infer_instance

private theorem zero_checked : ∀ (x : Fin 19) (a : Fin 2),
    ZeroFirst x a := by decide +kernel

theorem zero_first (x : Fin 19) (a : Fin 2) :
    (zero31 x a).take 8=[8,10,9,15,8,10,8,7] ∧
    (zero31 x a).getD 8 0≤10 :=
  zero_checked x a

def small32 (v : Fin 11) (b : Fin 2) : List Nat :=
  (step 31 [8,10,9,15,8,10,8,7,v.val] b.val).take 9
def small33 (v : Fin 11) (b c : Fin 2) : List Nat :=
  (step 32 (small32 v b) c.val).take 8

private def SmallGate (v : Fin 11) (b c d : Fin 2) : Prop :=
  (v.val+b.val)/10=1 →
  ((small33 v b c).getD 7 0+d.val)/10=1 → False

private noncomputable instance (v : Fin 11) (b c d : Fin 2) :
    Decidable (SmallGate v b c d) := by
  unfold SmallGate
  infer_instance

private theorem small_checked : ∀ (v : Fin 11) (b c d : Fin 2),
    SmallGate v b c d := by decide +kernel

theorem small_excluded (v : Fin 11) (b c d : Fin 2)
    (gate31 : (v.val+b.val)/10=1)
    (gate33 : ((small33 v b c).getD 7 0+d.val)/10=1) : False :=
  small_checked v b c d gate31 gate33

def Coalesced (i a c e f g : Nat) (q27 q28 q29 q30 q31 : List Nat) : Prop :=
  (i=0 ∧ a=1 ∧ c=0 ∧ e=0 ∧ g=1 ∧
    Terminal13NineNineReturn.TailRows 10 0 10 0 7 q27 q28 q29 q30 q31) ∨
  (i=1 ∧ a=1 ∧ c=0 ∧ e=1 ∧ f=1 ∧ g=1 ∧
    Terminal13NineNineReturn.TailRows 12 4 14 9 7 q27 q28 q29 q30 q31)

theorem coalesced_profile (i a c d e f g : Nat)
    (q27 q28 q29 q30 q31 : List Nat)
    (p : Terminal13NineNineReturn.LateProfile i a c d e f g q27 q28 q29 q30 q31)
    (inlet25 : a=1) (value31 : q31.getD 7 0=7) (inlet31 : g=1) :
    Coalesced i a c e f g q27 q28 q29 q30 q31 := by
  rcases p with one | two | three | four | five
  · have clash : (0 : Nat)=1 := one.2.1.symm.trans inlet25
    omega
  · obtain ⟨hi,ha,hc,hr⟩ := two
    have he : e=0 := by
      rw [hr.2.2.2.2] at value31
      change 7+e=7 at value31
      omega
    exact Or.inl ⟨hi,ha,hc,he,inlet31,
      by simpa only [he,Nat.add_zero] using hr⟩
  · rw [three.2.2.2.2.2.2.2.2.2] at value31
    change (9 : Nat)=7 at value31
    omega
  · obtain ⟨hi,ha,hc,he,hr⟩ := four
    have hf : f=1 := by
      rw [hr.2.2.2.2] at value31
      change 6+f=7 at value31
      omega
    exact Or.inr ⟨hi,ha,hc,he,hf,inlet31,
      by simpa only [hf] using hr⟩
  · rw [five.2.2.2.2.2.2.2.2] at value31
    change 8+e=7 at value31
    omega

#print axioms return_certificate
#print axioms zero_first
#print axioms small_excluded
#print axioms coalesced_profile
end W20ScalarT240.Terminal13NineNineSix
