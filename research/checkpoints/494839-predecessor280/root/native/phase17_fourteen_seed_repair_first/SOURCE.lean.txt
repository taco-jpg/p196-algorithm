import P196.W20ScalarT240.Terminal17HighSixthAlgebra

namespace W20ScalarT240.Terminal17FourteenFuture
open ExceptionalPrefix Terminal76Boundary
open Terminal17HighSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def SeedProfile (x a c d t : Nat) : Prop :=
  (((x=13 ∧ a=1) ∨ (x=18 ∧ a=0)) ∧ c=1 ∧ t=d) ∨
  (x=18 ∧ a=1 ∧ ((c=0 ∧ t=1) ∨ (c=1 ∧ t=2)))

def SeedGate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  ((row19 (2 : Fin 5) x a b).getD 5 0+c.val)/10=1 →
  ∃ t : Fin 3, SeedProfile x.val a.val c.val d.val t.val ∧
    row21 (2 : Fin 5) x a b c d=[9,5,13,4,t.val]

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (SeedGate x a b c d) := by
  let P : Fin 3 → Prop := fun t =>
    SeedProfile x.val a.val c.val d.val t.val ∧
      row21 (2 : Fin 5) x a b c d=[9,5,13,4,t.val]
  have choices : ∀ t : Fin 3, t=0 ∨ t=1 ∨ t=2 := by
    intro t
    have values : t.val=0 ∨ t.val=1 ∨ t.val=2 := by omega
    rcases values with z | o | two
    · exact Or.inl (Fin.ext z)
    · exact Or.inr (Or.inl (Fin.ext o))
    · exact Or.inr (Or.inr (Fin.ext two))
  let decision : (t : Fin 3) → Decidable (P t) := by
    intro t
    dsimp only [P]
    unfold SeedProfile
    infer_instance
  let choose : Decidable (∃ t : Fin 3, P t) := by
    cases decision 0 with
    | isTrue h0 => exact isTrue ⟨0,h0⟩
    | isFalse h0 =>
      cases decision 1 with
      | isTrue h1 => exact isTrue ⟨1,h1⟩
      | isFalse h1 =>
        cases decision 2 with
        | isTrue h2 => exact isTrue ⟨2,h2⟩
        | isFalse h2 =>
          exact isFalse (by
            rintro ⟨t,ht⟩
            rcases choices t with z | o | two
            · exact h0 (z ▸ ht)
            · exact h1 (o ▸ ht)
            · exact h2 (two ▸ ht))
  letI : Decidable (∃ t : Fin 3, P t) := choose
  change Decidable (((row19 (2 : Fin 5) x a b).getD 5 0+c.val)/10=1 →
    ∃ t : Fin 3, P t)
  infer_instance

private theorem seed_thirteen : ∀ b c d : Fin 2,
    SeedGate (13 : Fin 19) (1 : Fin 2) b c d := by
  decide +kernel

private theorem seed_eighteen_zero : ∀ b c d : Fin 2,
    SeedGate (18 : Fin 19) (0 : Fin 2) b c d := by
  decide +kernel

private theorem seed_eighteen_one : ∀ b c d : Fin 2,
    SeedGate (18 : Fin 19) (1 : Fin 2) b c d := by
  decide +kernel

theorem seed_certificate (x : Fin 19) (a b c d : Fin 2)
    (cover : (x.val=13 ∧ a.val=1) ∨ (x.val=18 ∧ a.val=0) ∨
      (x.val=18 ∧ a.val=1)) : SeedGate x a b c d := by
  rcases cover with p | p | p
  · have xx : x=13 := Fin.ext p.1
    have aa : a=1 := Fin.ext p.2
    subst x
    subst a
    exact seed_thirteen b c d
  · have xx : x=18 := Fin.ext p.1
    have aa : a=0 := Fin.ext p.2
    subst x
    subst a
    exact seed_eighteen_zero b c d
  · have xx : x=18 := Fin.ext p.1
    have aa : a=1 := Fin.ext p.2
    subst x
    subst a
    exact seed_eighteen_one b c d

theorem seed_zero (x a c d t : Nat) (p : SeedProfile x a c d t)
    (ht : t=0) : ((x=13 ∧ a=1) ∨ (x=18 ∧ a=0)) ∧ c=1 ∧ d=0 := by
  rcases p with p | p
  · exact ⟨p.1,p.2.1,p.2.2.symm.trans ht⟩
  · rcases p.2.2 with q | q <;> omega

def tail22 (t : Fin 3) (e : Fin 2) : List Nat :=
  (step 21 [9,5,13,4,t.val] e.val).take 5
def tail23 (t : Fin 3) (e f : Fin 2) : List Nat :=
  (step 22 (tail22 t e) f.val).take 5
def tail24 (t : Fin 3) (e f g : Fin 2) : List Nat :=
  (step 23 (tail23 t e f) g.val).take 5
def tail25 (t : Fin 3) (e f g h : Fin 2) : List Nat :=
  (step 24 (tail24 t e f g) h.val).take 4

def TailProfile (t e g h : Nat) (q22 q23 q24 q25 : List Nat) : Prop :=
  t=0 ∧ e=0 ∧ g=0 ∧ h=1 ∧
  q22=[18,11,6,9,0] ∧ q23=[16,11,8,15,9] ∧
  q24=[14,3,18,10,9] ∧ q25=[8,12,10,1]

def TailGate (t : Fin 3) (e f g h : Fin 2) : Prop :=
  tail25 t e f g h=[8,12,(tail25 t e f g h).getD 2 0,
    (tail25 t e f g h).getD 3 0] ∧
  ((tail25 t e f g h).getD 2 0=10 ∨ (tail25 t e f g h).getD 2 0=11) ∧
  ((tail25 t e f g h).getD 2 0≠11 →
    (tail25 t e f g h).getD 3 0≠0 →
    TailProfile t.val e.val g.val h.val
      (tail22 t e) (tail23 t e f) (tail24 t e f g) (tail25 t e f g h))

set_option synthInstance.maxSize 4096 in
private noncomputable instance (t : Fin 3) (e f g h : Fin 2) :
    Decidable (TailGate t e f g h) := by
  unfold TailGate TailProfile
  infer_instance

private theorem tail_zero : ∀ e f g h : Fin 2, TailGate (0 : Fin 3) e f g h := by
  decide +kernel
private theorem tail_one : ∀ e f g h : Fin 2, TailGate (1 : Fin 3) e f g h := by
  decide +kernel
private theorem tail_two : ∀ e f g h : Fin 2, TailGate (2 : Fin 3) e f g h := by
  decide +kernel

theorem tail_certificate (t : Fin 3) (e f g h : Fin 2) : TailGate t e f g h := by
  have cases_t : t.val=0 ∨ t.val=1 ∨ t.val=2 := by omega
  rcases cases_t with z | o | two
  · have eq : t=0 := Fin.ext z
    subst t
    exact tail_zero e f g h
  · have eq : t=1 := Fin.ext o
    subst t
    exact tail_one e f g h
  · have eq : t=2 := Fin.ext two
    subst t
    exact tail_two e f g h

theorem tail_selection (t : Fin 3) (e f g h : Fin 2)
    (not11 : (tail25 t e f g h).getD 2 0≠11)
    (not0 : (tail25 t e f g h).getD 3 0≠0) :
    TailProfile t.val e.val g.val h.val
      (tail22 t e) (tail23 t e f) (tail24 t e f g) (tail25 t e f g h) :=
  (tail_certificate t e f g h).2.2 not11 not0

#print axioms seed_certificate
#print axioms seed_zero
#print axioms tail_certificate
#print axioms tail_selection
end W20ScalarT240.Terminal17FourteenFuture
