import P196.W20ScalarT240.Terminal25OtherFourthAlgebra

namespace W20ScalarT240.Terminal21SevenThreeNine
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def seed22 : List Nat :=
  (step 21 [9,5,13,7,3,9] 1).take 6
def seed23 (b : Fin 2) : List Nat :=
  (step 22 seed22 b.val).take 6
def seed24 (b c : Fin 2) : List Nat :=
  (step 23 (seed23 b) c.val).take 6
def seed25 (b c d : Fin 2) : List Nat :=
  (step 24 (seed24 b c) d.val).take 5

theorem seed_certificate : ∀ b c d : Fin 2,
    seed22=[18,11,6,15,7,9] ∧
    seed23 b=[16,11,8,12,13,16+b.val] ∧
    seed24 b c=[14,3,18,5,8,13+2*b.val+c.val] ∧
    seed25 b c d=[8,12,14,13,12+2*b.val+c.val] := by
  decide +kernel

def row26 (t : Fin 4) (e : Fin 2) : List Nat :=
  (step 25 [8,12,14,13,12+t.val] e.val).take 5
def row27 (t : Fin 4) (e f : Fin 2) : List Nat :=
  (step 26 (row26 t e) f.val).take 5
def row28 (t : Fin 4) (e f g : Fin 2) : List Nat :=
  (step 27 (row27 t e f) g.val).take 5
def row29 (t : Fin 4) (e f g h : Fin 2) : List Nat :=
  (step 28 (row28 t e f g) h.val).take 4

def TailProfile (t e g : Nat) (q26 q27 q28 q29 : List Nat) : Prop :=
  t=2 ∧ e=1 ∧ g=0 ∧
  q26=[17,5,10,8,10] ∧
  q27=[14,13,6,9,9] ∧
  q28=[9,7,13,18,18] ∧
  q29=[17,11,13,18]

set_option synthInstance.maxSize 4096 in
private noncomputable instance (t e g : Nat) (q26 q27 q28 q29 : List Nat) :
    Decidable (TailProfile t e g q26 q27 q28 q29) := by
  unfold TailProfile
  infer_instance

private def TailGate (t : Fin 4) (e f g h : Fin 2) : Prop :=
  ((row27 t e f).getD 4 0+g.val)/10=0 →
  TailProfile t.val e.val g.val
    (row26 t e) (row27 t e f) (row28 t e f g) (row29 t e f g h)

private noncomputable instance (t : Fin 4) (e f g h : Fin 2) :
    Decidable (TailGate t e f g h) := by
  unfold TailGate
  infer_instance

private theorem tail_finite : ∀ t : Fin 4, ∀ e f g h : Fin 2,
    TailGate t e f g h := by
  decide +kernel

theorem tail_certificate (t : Fin 4) (e f g h : Fin 2)
    (gate27 : ((row27 t e f).getD 4 0+g.val)/10=0) :
    TailProfile t.val e.val g.val
      (row26 t e) (row27 t e f) (row28 t e f g) (row29 t e f g h) :=
  tail_finite t e f g h gate27

/-- The old four-column profile is projected at the actual fourth13
and actual cut25four=1. Its rows and other carries remain unrestricted. -/
theorem fourteen_thirteen_port (x a c d h : Nat) (q26 q27 q28 q29 : List Nat)
    (p : Terminal25OtherFourth.Profile 14 x a c d h q26 q27 q28 q29)
    (hx : x=13) (ha : a=1) : c=0 := by
  rcases p with p | p
  · rcases p.2.2 with p | p | p | p | p | p
    · exact p.2.2.1
    · exact False.elim (Nat.zero_ne_one (p.2.1.symm.trans ha))
    · exact p.2.2.1
    · exact p.2.2.1
    · exact False.elim ((by decide : (17 : Nat)≠13) (p.1.symm.trans hx))
    · exact p.2.2.1
  · exact False.elim ((by decide : (14 : Nat)≠15) p.1)

#print axioms seed_certificate
#print axioms tail_certificate
#print axioms fourteen_thirteen_port
end W20ScalarT240.Terminal21SevenThreeNine
