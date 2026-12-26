import P196.UniformCapGluing.RightPrefixFourApplication
import P196.UniformCapGluing.RightPrefixThreeChunkLookup

/-! A local two-step obstruction. Literal lists are proposals; their complete
coverage and each physical transition are separate kernel-checked obligations.
No equality of temporal coefficient rows is assumed. -/
namespace N76RightPrefixFour.LocalCut
open N152CarrySeparation N76UniformCapGluing N76RightInteriorCoherence
open N76UniformCapPrefixGraph N76RightPrefixThree
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev Triple := Nat × Nat × Nat
def triples000 : List Triple := [
  (2,0,0),
  (2,2,0),
  (11,2,0),
  (11,5,0),
  (0,6,0),
  (4,6,0),
  (6,6,0),
  (6,8,0),
  (11,11,0),
  (11,14,0),
  (2,0,1),
  (0,1,1),
  (2,5,1),
  (11,5,1),
  (0,6,1),
  (4,6,1),
  (2,7,1),
  (11,7,1),
  (4,8,1),
  (6,8,1),
  (11,14,1),
  (11,16,1),
  (0,0,2),
  (2,0,2),
  (0,1,2),
  (2,2,2),
  (11,2,2),
  (4,6,2),
  (6,6,2),
  (2,7,2),
  (4,7,2),
  (11,7,2),
  (4,8,2),
  (2,11,2),
  (11,11,2),
  (6,15,2),
  (11,16,2),
  (0,0,3),
  (0,1,3),
  (0,6,3),
  (2,6,3),
  (4,6,3),
  (6,6,3),
  (11,6,3),
  (4,7,3),
  (4,8,3),
  (6,15,3),
  (11,15,3),
  (0,0,4),
  (2,0,4),
  (0,1,4),
  (2,2,4),
  (11,2,4),
  (0,5,4),
  (4,5,4),
  (2,6,4),
  (6,6,4),
  (11,6,4),
  (4,7,4),
  (11,9,4),
  (2,11,4),
  (11,11,4),
  (4,14,4),
  (6,15,4),
  (11,15,4),
  (2,0,5),
  (2,2,5),
  (11,2,5),
  (2,4,5),
  (11,4,5),
  (0,5,5),
  (2,6,5),
  (6,6,5),
  (11,6,5),
  (4,7,5),
  (2,11,5),
  (11,11,5),
  (11,13,5),
  (6,15,5),
  (11,15,5),
  (0,0,6),
  (2,0,6),
  (0,1,6),
  (2,2,6),
  (11,2,6),
  (2,4,6),
  (11,4,6),
  (0,5,6),
  (2,6,6),
  (11,6,6),
  (4,8,6),
  (2,11,6),
  (11,11,6),
  (11,13,6),
  (11,15,6),
  (0,0,7),
  (2,0,7),
  (0,1,7),
  (2,2,7),
  (11,2,7),
  (2,4,7),
  (11,4,7),
  (0,5,7),
  (4,7,7),
  (4,8,7),
  (2,11,7),
  (11,11,7),
  (11,13,7),
  (0,0,8),
  (2,0,8),
  (0,1,8),
  (0,2,8),
  (2,4,8),
  (11,4,8),
  (0,5,8),
  (2,6,8),
  (6,6,8),
  (11,6,8),
  (4,8,8),
  (11,13,8),
  (6,15,8),
  (11,15,8),
  (0,0,9),
  (2,0,9),
  (0,1,9),
  (0,2,9),
  (2,2,9),
  (11,2,9),
  (2,4,9),
  (11,4,9),
  (0,5,9),
  (4,5,9),
  (6,5,9),
  (2,6,9),
  (6,6,9),
  (11,6,9),
  (4,7,9),
  (6,9,9),
  (11,9,9),
  (2,11,9),
  (11,11,9),
  (11,14,9),
  (6,15,9),
  (11,16,9),
  (2,0,10),
  (0,1,10),
  (2,5,10),
  (11,5,10),
  (0,6,10),
  (4,6,10),
  (2,7,10),
  (11,7,10),
  (4,8,10),
  (6,8,10),
  (11,9,10),
  (11,14,10),
  (11,16,10),
  (0,0,11),
  (2,0,11),
  (0,1,11),
  (2,2,11),
  (11,2,11),
  (4,6,11),
  (6,6,11),
  (2,7,11),
  (4,7,11),
  (11,7,11),
  (4,8,11),
  (11,9,11),
  (2,11,11),
  (11,11,11),
  (6,15,11),
  (11,16,11),
  (0,0,12),
  (0,1,12),
  (0,6,12),
  (2,6,12),
  (4,6,12),
  (6,6,12),
  (11,6,12),
  (4,7,12),
  (4,8,12),
  (6,15,12),
  (11,15,12),
  (0,0,13),
  (2,0,13),
  (0,1,13),
  (2,2,13),
  (11,2,13),
  (0,5,13),
  (4,5,13),
  (2,6,13),
  (6,6,13),
  (11,6,13),
  (4,7,13),
  (11,9,13),
  (2,11,13),
  (11,11,13),
  (4,14,13),
  (6,15,13),
  (11,15,13),
  (2,0,14),
  (2,2,14),
  (11,2,14),
  (2,4,14),
  (11,4,14),
  (0,5,14),
  (2,6,14),
  (6,6,14),
  (11,6,14),
  (4,7,14),
  (11,9,14),
  (2,11,14),
  (11,11,14),
  (11,13,14),
  (6,15,14),
  (11,15,14),
  (0,0,15),
  (2,0,15),
  (0,1,15),
  (2,2,15),
  (11,2,15),
  (2,4,15),
  (11,4,15),
  (0,5,15),
  (2,6,15),
  (11,6,15),
  (4,8,15),
  (11,9,15),
  (2,11,15),
  (11,11,15),
  (11,13,15),
  (11,15,15),
  (0,0,16),
  (2,0,16),
  (0,1,16),
  (2,2,16),
  (11,2,16),
  (2,4,16),
  (11,4,16),
  (0,5,16),
  (4,7,16),
  (4,8,16),
  (11,9,16),
  (2,11,16),
  (11,11,16),
  (11,13,16),
  (0,0,17),
  (2,0,17),
  (0,1,17),
  (0,2,17),
  (2,4,17),
  (11,4,17),
  (0,5,17),
  (2,6,17),
  (6,6,17),
  (11,6,17),
  (4,8,17),
  (11,9,17),
  (11,13,17),
  (6,15,17),
  (11,15,17),
  (0,0,18),
  (2,0,18),
  (0,1,18),
  (0,2,18),
  (2,2,18),
  (0,5,18),
  (4,5,18),
  (6,5,18),
  (6,6,18),
  (4,7,18),
  (6,9,18),
  (11,9,18),
  (2,11,18),
  (11,11,18),
  (4,14,18),
  (6,14,18),
  (6,15,18)
]

def triples001 : List Triple := [
  (4,2,0),
  (4,2,1),
  (4,4,1),
  (2,0,2),
  (2,1,2),
  (4,2,2),
  (4,4,2),
  (2,0,3),
  (2,1,3),
  (2,0,4),
  (2,1,4),
  (4,2,4),
  (4,4,4),
  (4,7,4),
  (2,1,5),
  (4,2,5),
  (4,7,5),
  (8,12,5),
  (2,0,6),
  (4,2,6),
  (4,4,6),
  (2,6,6),
  (4,7,6),
  (4,9,6),
  (6,10,6),
  (8,12,6),
  (2,0,7),
  (2,1,7),
  (4,2,7),
  (4,4,7),
  (2,6,7),
  (6,10,7),
  (2,0,8),
  (2,1,8),
  (4,2,8),
  (4,4,8),
  (4,9,8),
  (6,10,8),
  (8,12,8),
  (8,14,8),
  (8,16,8),
  (2,0,9),
  (2,1,9),
  (4,1,9),
  (4,2,9),
  (4,4,9),
  (2,5,9),
  (2,6,9),
  (4,6,9),
  (4,8,9),
  (4,9,9),
  (6,9,9),
  (6,10,9),
  (6,11,9),
  (6,12,9),
  (8,12,9),
  (8,14,9),
  (8,16,9),
  (2,1,10),
  (2,2,10),
  (4,2,10),
  (2,5,10),
  (4,6,10),
  (4,8,10),
  (6,11,10),
  (6,12,10),
  (8,12,10),
  (2,2,11),
  (4,4,11),
  (2,5,11),
  (4,6,11),
  (4,8,11),
  (6,11,11),
  (6,12,11),
  (8,12,11),
  (2,2,12),
  (4,4,12),
  (2,5,12),
  (4,6,12),
  (4,8,12),
  (6,11,12),
  (2,5,13),
  (4,1,14),
  (2,5,14),
  (4,6,14),
  (4,8,14),
  (6,9,14),
  (6,11,14),
  (8,11,14),
  (6,12,14),
  (8,12,14),
  (2,5,15),
  (6,12,15),
  (8,12,15),
  (4,8,16),
  (6,11,16),
  (6,12,16),
  (8,12,16)
]

def triples002 : List Triple := [
  (4,3,0),
  (13,3,0),
  (8,4,0),
  (4,5,0),
  (13,5,0),
  (4,11,0),
  (8,13,0),
  (17,13,0),
  (8,17,0),
  (4,3,1),
  (13,3,1),
  (4,5,1),
  (8,5,1),
  (13,5,1),
  (17,5,1),
  (4,11,1),
  (8,4,2),
  (4,5,2),
  (13,5,2),
  (17,5,2),
  (4,11,2),
  (8,13,2),
  (8,4,3),
  (4,5,3),
  (13,5,3),
  (17,5,3),
  (8,8,3),
  (8,9,3),
  (8,13,3),
  (8,17,3),
  (4,0,4),
  (13,3,4),
  (8,4,4),
  (4,5,4),
  (13,5,4),
  (17,5,4),
  (8,8,4),
  (8,9,4),
  (8,13,4),
  (8,17,4),
  (4,0,5),
  (4,2,5),
  (13,3,5),
  (8,4,5),
  (8,8,5),
  (4,11,5),
  (8,13,5),
  (8,17,5),
  (4,0,6),
  (4,2,6),
  (4,11,6),
  (4,0,7),
  (4,2,7),
  (4,11,7),
  (4,0,8),
  (8,4,8),
  (8,8,8),
  (8,13,8),
  (8,17,8),
  (4,0,9),
  (13,0,9),
  (4,2,9),
  (13,2,9),
  (4,3,9),
  (8,3,9),
  (13,3,9),
  (17,3,9),
  (8,4,9),
  (17,4,9),
  (8,8,9),
  (17,8,9),
  (8,9,9),
  (13,9,9),
  (4,11,9),
  (8,13,9),
  (8,14,9),
  (8,17,9),
  (4,2,10),
  (13,3,10),
  (13,5,10),
  (17,5,10),
  (4,11,10),
  (8,14,10),
  (4,2,11),
  (8,4,11),
  (17,4,11),
  (13,5,11),
  (17,5,11),
  (4,11,11),
  (8,14,11),
  (8,4,12),
  (17,4,12),
  (13,5,12),
  (17,5,12),
  (8,8,12),
  (8,14,12),
  (8,17,12),
  (8,18,12),
  (4,0,13),
  (13,0,13),
  (13,3,13),
  (8,4,13),
  (17,4,13),
  (13,5,13),
  (17,5,13),
  (8,8,13),
  (4,12,13),
  (8,14,13),
  (8,17,13),
  (8,18,13),
  (4,0,14),
  (13,0,14),
  (4,2,14),
  (13,3,14),
  (8,4,14),
  (17,4,14),
  (8,8,14),
  (4,12,14),
  (4,0,15),
  (13,0,15),
  (4,2,15),
  (4,0,16),
  (13,0,16),
  (4,2,16),
  (8,18,16),
  (4,0,17),
  (13,0,17),
  (8,4,17),
  (17,4,17),
  (8,8,17),
  (17,8,17),
  (8,18,17),
  (4,0,18),
  (13,0,18),
  (8,4,18),
  (17,4,18),
  (8,8,18),
  (17,8,18),
  (4,12,18),
  (8,12,18),
  (17,12,18),
  (8,18,18)
]

def triples112 : List Triple := [
  (5,14,4),
  (14,14,4),
  (14,4,5),
  (5,13,5),
  (5,14,5),
  (14,14,5),
  (5,16,5),
  (14,16,5),
  (14,4,6),
  (14,6,6),
  (5,13,6),
  (14,14,6),
  (5,15,6),
  (5,16,6),
  (14,16,6),
  (14,5,7),
  (14,6,7),
  (14,14,7),
  (5,15,7),
  (5,16,7),
  (14,16,7),
  (14,4,8),
  (14,5,8),
  (5,13,8),
  (14,14,8),
  (14,5,9),
  (14,6,9),
  (14,7,9),
  (5,9,9),
  (5,9,10),
  (5,9,11),
  (5,9,12),
  (14,5,13),
  (5,9,13),
  (14,14,13),
  (14,5,14),
  (14,7,14),
  (5,9,14),
  (5,13,14),
  (14,14,14),
  (14,16,14),
  (14,5,15),
  (14,7,15),
  (5,9,15),
  (5,13,15),
  (14,13,15),
  (14,14,15),
  (5,15,15),
  (14,16,15),
  (14,5,16),
  (14,7,16),
  (5,9,16),
  (14,14,16),
  (5,15,16),
  (14,16,16),
  (14,5,17),
  (5,9,17),
  (5,13,17),
  (14,13,17),
  (14,14,17),
  (5,7,18),
  (14,7,18),
  (14,16,18)
]

def triples113 : List Triple := [
  (10,15,0),
  (10,15,1),
  (10,15,2),
  (10,15,3),
  (10,15,4),
  (10,15,5),
  (10,15,6),
  (10,15,7),
  (10,9,9),
  (10,10,9),
  (10,15,9),
  (10,9,10),
  (10,10,10),
  (10,10,11),
  (10,9,12),
  (10,10,12),
  (10,11,12),
  (10,12,12),
  (10,10,13),
  (10,11,13),
  (10,12,13),
  (10,12,14),
  (10,10,15),
  (10,11,16),
  (10,12,16),
  (10,12,17)
]

def rootPacked (a b q : Nat) : Nat :=
  match a+19*b+361*q with
  | 458 => 0x16db6db6db6db6d
  | 496 => 0x16db6db6db6db6d
  | 857 => 0xe5b6db64b6db6d
  | 1714 => 0x16db6492db6c924
  | 3707 => 0xedb6db6db6db6d
  | 3745 => 0xedb6db6db6db6d
  | 4106 => 0x125b6db6cb6db6d
  | 4963 => 0x16db64925b6c923
  | 6768 => 0x16db6db6db6db6d
  | _ => 0

def rootIn (a b q r : Nat) : Bool :=
  decide ((rootPacked a b q / 8^r)%2=1)
def rootOut (a b q r : Nat) : Bool :=
  decide ((rootPacked a b q / 8^r)%8=4)
def firstPairBad (a b : Nat) : Prop :=
  (a=2 ∧ (b=5 ∨ b=7)) ∨ (a=4 ∧ b=14)
instance (a b : Nat) : Decidable (firstPairBad a b) := by
  unfold firstPairBad
  infer_instance
def badPrev (a b q r : Nat) : Bool :=
  ([4532, 4893, 81444, 31968, 32329, 39188, 115739, 129457] : List Nat).contains (a+19*b+361*q+6859*r)

def badNext (a b q r : Nat) : Bool :=
  ([72014, 78873, 85732, 30862, 37721, 44580, 51439, 58298, 24003] : List Nat).contains (a+19*b+361*q+6859*r)

def leftOuterPort (a b q r beta : Nat) : Prop :=
  match localStep4 true false 14 a b q r 0 beta with
  | none => True
  | some (x,y,z,w) => badPrev x y z w=false

instance (a b q r beta : Nat) : Decidable (leftOuterPort a b q r beta) := by
  unfold leftOuterPort
  split <;> infer_instance

def leftInnerPort (a b q r e beta : Nat) : Prop :=
  match localStep4 false true 10 a b q r e beta with
  | none => True
  | some (x,y,z,w) => rootIn x y z w=false

instance (a b q r e beta : Nat) : Decidable (leftInnerPort a b q r e beta) := by
  unfold leftInnerPort
  split <;> infer_instance

def rightInnerPort (a b q r beta : Nat) : Prop :=
  match localStep4 true false 2 a b q r 0 beta with
  | none => True
  | some (x,y,z,w) => (x,y,z)∈triples001 → badNext x y z w=true

instance (a b q r beta : Nat) : Decidable (rightInnerPort a b q r beta) := by
  unfold rightInnerPort
  split <;> infer_instance

def rightOuterPort (a b q r beta : Nat) : Prop :=
  match localStep4 false false 4 a b q r 0 beta with
  | none => True
  | some (x,y,z,_w) => (x,y,z)∉triples002

instance (a b q r beta : Nat) : Decidable (rightOuterPort a b q r beta) := by
  unfold rightOuterPort
  split <;> infer_instance

def leftOuterCheck : Bool :=
  triples112.all fun (a,b,q) => decide (
    ∀ (r : Fin 19) (beta : Fin 2),
    leftOuterPort a b q r beta)

def leftInnerCheck : Bool :=
  triples113.all fun (a,b,q) => decide (
    ∀ (r e : Fin 19) (beta : Fin 2), badPrev a b q r=false →
    leftInnerPort a b q r e beta)

def rightInnerCheck : Bool :=
  triples000.all fun (a,b,q) => decide (
    ∀ (r : Fin 19) (beta : Fin 2), rootOut a b q r=true →
    rightInnerPort a b q r beta)

def rightOuterCheck : Bool :=
  triples001.all fun (a,b,q) => decide (
    ∀ (r : Fin 19) (beta : Fin 2), badNext a b q r=true →
    rightOuterPort a b q r beta)

def rootChoiceCheck : Bool :=
  triples000.all fun (a,b,q) => decide (
    ∀ r : Fin 19, firstPairBad a b →
      rootIn a b q r=true ∨ rootOut a b q r=true)


structure State where
  a : Nat
  b : Nat
  q : Nat
  r : Fin 19

def Allowed (L : List Triple) (s : State) : Prop :=
  (s.a,s.b,s.q)∈L
def Edge (H m : Bool) (u : Nat) (s t : State) : Prop :=
  LocalEdge4 H m u s.a s.b s.q s.r t.a t.b t.q t.r

private theorem left_outer (hc : leftOuterCheck=true) (s t : State)
    (ha : Allowed triples112 s) (he : Edge true false 14 s t) :
    badPrev t.a t.b t.q t.r=false := by
  obtain ⟨_,e,beta,_,hb,hm,hs⟩ := he
  have hz := hm rfl
  subst e
  have hh := of_decide_eq_true ((List.all_eq_true.mp hc) (s.a,s.b,s.q) ha)
  have hh' := hh s.r ⟨beta,by omega⟩
  unfold leftOuterPort at hh'
  rw [hs] at hh'
  exact hh'

private theorem left_inner (hc : leftInnerCheck=true) (s t : State)
    (ha : Allowed triples113 s) (he : Edge false true 10 s t)
    (hp : badPrev s.a s.b s.q s.r=false) :
    rootIn t.a t.b t.q t.r=false := by
  obtain ⟨_,e,beta,he,hb,_,hs⟩ := he
  have hh := of_decide_eq_true ((List.all_eq_true.mp hc) (s.a,s.b,s.q) ha)
  have hh' := hh s.r ⟨e,by omega⟩ ⟨beta,by omega⟩ hp
  unfold leftInnerPort at hh'
  rw [hs] at hh'
  exact hh'

private theorem right_inner (hc : rightInnerCheck=true) (s t : State)
    (ha : Allowed triples000 s) (ht : Allowed triples001 t)
    (he : Edge true false 2 s t) (hp : rootOut s.a s.b s.q s.r=true) :
    badNext t.a t.b t.q t.r=true := by
  obtain ⟨_,e,beta,_,hb,hm,hs⟩ := he
  have hz := hm rfl
  subst e
  have hh := of_decide_eq_true ((List.all_eq_true.mp hc) (s.a,s.b,s.q) ha)
  have hh' := hh s.r ⟨beta,by omega⟩ hp
  unfold rightInnerPort at hh'
  rw [hs] at hh'
  exact hh' ht

private theorem right_outer (hc : rightOuterCheck=true) (s t : State)
    (ha : Allowed triples001 s) (he : Edge false false 4 s t)
    (hp : badNext s.a s.b s.q s.r=true) :
    ¬ Allowed triples002 t := by
  obtain ⟨_,e,beta,_,hb,hm,hs⟩ := he
  have hz := hm rfl
  subst e
  have hh := of_decide_eq_true ((List.all_eq_true.mp hc) (s.a,s.b,s.q) ha)
  have hh' := hh s.r ⟨beta,by omega⟩ hp
  unfold rightOuterPort at hh'
  rw [hs] at hh'
  exact hh'

/-- Four physical edges and the explicit five table memberships suffice.
All finite checks are hypotheses here, discharged in the final application.
The left edges are the actual closing edges226→227→0 of a228 cap. -/
theorem local_path_exclusion
    (hA : leftOuterCheck=true) (hB : leftInnerCheck=true)
    (hC : rightInnerCheck=true) (hD : rightOuterCheck=true)
    (hE : rootChoiceCheck=true)
    (pp p x y yy : State)
    (hpp : Allowed triples112 pp) (hp : Allowed triples113 p)
    (hx : Allowed triples000 x) (hy : Allowed triples001 y)
    (hyy : Allowed triples002 yy)
    (eA : Edge true false 14 pp p) (eB : Edge false true 10 p x)
    (eC : Edge true false 2 x y) (eD : Edge false false 4 y yy) :
    ¬ firstPairBad x.a x.b := by
  intro hbad
  have hp0 := left_outer hA pp p hpp eA
  have hx0 := left_inner hB p x hp eB hp0
  have hh := of_decide_eq_true ((List.all_eq_true.mp hE) (x.a,x.b,x.q) hx)
  rcases hh x.r hbad with hi | ho
  · simp [hx0] at hi
  · have hy1 := right_inner hC x y hx hy eC ho
    exact right_outer hD y yy hy eD hy1 hyy

#print axioms local_path_exclusion

end N76RightPrefixFour.LocalCut
