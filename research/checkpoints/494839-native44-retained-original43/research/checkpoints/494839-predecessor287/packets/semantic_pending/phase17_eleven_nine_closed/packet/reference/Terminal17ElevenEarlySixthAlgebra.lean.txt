import P196.W20ScalarT240.Terminal13TwelveSixthAlgebra
import P196.W20ScalarT240.Terminal17HighSixthAlgebra
import P196.W20ScalarT240.Terminal25OtherFourthAlgebra

namespace W20ScalarT240.Terminal17ElevenEarlySixth
open ExceptionalPrefix Terminal76Boundary Terminal13TwelveSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem early_selection : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    (x.val+a.val)/10=1 →
    (sixth15 x.val a.val b.val+c.val)/10=1 →
    fifth17 x.val a.val b.val c.val d.val=11 → x.val≠14 →
    ((x.val=12 ∧ a.val=1) ∨ (x.val=17 ∧ a.val=0)) ∧
    c.val=0 ∧ sixth15 x.val a.val b.val=11 ∧
    sixth16 x.val a.val b.val c.val=3 := by
  set_option synthInstance.maxSize 4096 in
    decide +kernel

def sourceSixth (i : Fin 2) : Nat := if i.val=0 then 12 else 17
def row14 (i : Fin 2) (y : Fin 19) (e : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,12,sourceSixth i,y.val] e.val).take 7
def row15 (i : Fin 2) (y : Fin 19) (e b : Fin 2) : List Nat :=
  (step 14 (row14 i y e) b.val).take 7
def row16 (i : Fin 2) (y : Fin 19) (e b c : Fin 2) : List Nat :=
  (step 15 (row15 i y e b) c.val).take 7
def row17 (i : Fin 2) (y : Fin 19) (e b c d : Fin 2) : List Nat :=
  (step 16 (row16 i y e b c) d.val).take 6

def SeventhProfile (i e b c x : Nat) (q14 q15 q16 q17 : List Nat) : Prop :=
  5≤x ∧ x≤9 ∧ q17=[10,7,8,11,11,x] ∧
  ((x=5 ∨ x=6) → i=1 ∧ e=0 ∧ b=0 ∧ c=x-5 ∧
    q14=[17,12,12,17,5,15,9] ∧ q15=[8,11,6,11,13,11,5] ∧
    q16=[17,2,14,3,8,3,6+x])

set_option synthInstance.maxSize 4096 in
private noncomputable instance (i e b c x : Nat) (q14 q15 q16 q17 : List Nat) :
    Decidable (SeventhProfile i e b c x q14 q15 q16 q17) := by
  unfold SeventhProfile
  infer_instance

def SeventhGate (i : Fin 2) (y : Fin 19) (e b c d : Fin 2) : Prop :=
  (y.val+e.val)/10=1-i.val →
  ((row15 i y e b).getD 6 0+c.val)/10=0 →
  (row17 i y e b c d).getD 5 0≤9 →
  SeventhProfile i.val e.val b.val c.val ((row17 i y e b c d).getD 5 0)
    (row14 i y e) (row15 i y e b) (row16 i y e b c) (row17 i y e b c d)

private noncomputable instance (i : Fin 2) (y : Fin 19) (e b c d : Fin 2) :
    Decidable (SeventhGate i y e b c d) := by unfold SeventhGate; infer_instance

private theorem seventh_zero : ∀ y : Fin 19, ∀ e b c d : Fin 2,
    SeventhGate 0 y e b c d := by decide +kernel
private theorem seventh_one : ∀ y : Fin 19, ∀ e b c d : Fin 2,
    SeventhGate 1 y e b c d := by decide +kernel

theorem seventh_certificate (i : Fin 2) (y : Fin 19) (e b c d : Fin 2) :
    SeventhGate i y e b c d := by
  rcases i with ⟨i,hi⟩
  have cases : i=0 ∨ i=1 := by omega
  rcases cases with rfl | rfl
  · exact seventh_zero y e b c d
  · exact seventh_one y e b c d

theorem six_gate : ∀ a b c d e : Fin 2,
    (((Terminal17HighSixth.row21 1 6 a b c d).getD 4 0+e.val)/10=
      ((Terminal17HighSixth.row19 1 6 a b).getD 5 0+c.val)/10) →
    a.val=0 ∧ c.val=0 ∧ e.val=0 ∧
    Terminal17HighSixth.row21 1 6 a b c d=[9,5,13,7,9] := by
  decide +kernel

theorem seven_incompatible : ∀ a b c d e : Fin 2,
    ((Terminal17HighSixth.row21 1 7 a b c d).getD 4 0+e.val)/10≠
      ((Terminal17HighSixth.row19 1 7 a b).getD 5 0+c.val)/10 := by
  decide +kernel

theorem nine_tail_rows : ∀ f g h : Fin 2,
    (step 21 [9,5,13,7,9] 0).take 5=[18,11,6,15,18] ∧
    (step 22 [18,11,6,15,18] f.val).take 5=[16,11,8,12,15] ∧
    (step 23 [16,11,8,12,15] g.val).take 5=[14,3,18,5,11+g.val] ∧
    (step 24 [14,3,18,5,11+g.val] h.val).take 4=[8,12,14,7+g.val] := by
  decide +kernel

theorem fourteen_lower (x a c d h : Nat) (q26 q27 q28 q29 : List Nat)
    (p : Terminal25OtherFourth.Profile 14 x a c d h q26 q27 q28 q29) : 11≤x := by
  rcases p with p | p
  · rcases p.2.2 with p | p | p | p | p | p <;> rw [p.1] <;> decide
  · exact False.elim ((by decide : (14 : Nat)≠15) p.1)

theorem eight_nine_cut19 : ∀ b c : Fin 2,
    ((Terminal17HighSixth.row19 1 8 1 b).getD 5 0+c.val)/10=1 ∧
    ((Terminal17HighSixth.row19 1 9 0 b).getD 5 0+c.val)/10=1 := by
  decide +kernel

theorem eight_nine_source_cut (x a : Nat)
    (p : Terminal17HighSixth.SixthCover 11 x a) (hx : x=8 ∨ x=9) :
    (x=8 ∧ a=1) ∨ (x=9 ∧ a=0) := by
  simp only [Terminal17HighSixth.SixthCover,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at p
  omega

#print axioms early_selection
#print axioms seventh_certificate
#print axioms six_gate
#print axioms seven_incompatible
#print axioms nine_tail_rows
#print axioms fourteen_lower
#print axioms eight_nine_cut19
#print axioms eight_nine_source_cut
end W20ScalarT240.Terminal17ElevenEarlySixth
