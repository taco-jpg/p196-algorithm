import P196.W20ScalarT240.Terminal17HighSixthAlgebra
import P196.W20ScalarT240.Terminal17ElevenHighFifthAlgebra
import P196.W20ScalarT240.Terminal25TenFullAlgebra
import P196.W20ScalarT240.Terminal25OtherFourthAlgebra

namespace W20ScalarT240.Terminal17FifteenFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def cut21 (r : Fin 3) : Nat := if r.val=2 then 1 else 0
def cut23 (r : Fin 3) : Nat := if r.val=2 then 0 else 1
def third25 (r : Fin 3) : Nat := if r.val=1 then 14 else 10
def fourth22 (r : Fin 3) : Nat := [13,15,18].getD r.val 0
def fourth23 (r : Fin 3) : Nat := [10,12,15].getD r.val 0
def fourth24 (r : Fin 3) : Nat := [1,5,10].getD r.val 0

structure RouteData (r : Fin 3) (a c e g : Nat)
    (q20 q21 q22 q23 q24 q25 : List Nat) : Prop where
  source17 : a=if r.val=0 then 0 else 1
  middle19 : c=if r.val=1 then 0 else 1
  inlet21 : e=cut21 r
  inlet23 : g=cut23 r
  row20 : q20=[12,15,9,3,12+r.val]
  row21 : q21=[9,5,13,6+r.val]
  row22 : q22=[18,11,6,fourth22 r]
  row23 : q23=[16,11,8,fourth23 r]
  row24 : q24=[14,3,18,fourth24 r]
  row25 : q25=[8,12,third25 r]

private theorem six_selection (e f g h : Nat) (q22 q23 q24 q25 : List Nat)
    (p : Terminal21ThirteenLowFourth.Profile 6 e f g h q22 q23 q24 q25)
    (values : q25.getD 2 0=10 ∨ q25.getD 2 0=14) :
    e=0 ∧ g=1 ∧ q22=[18,11,6,13] ∧ q23=[16,11,8,10] ∧
      q24=[14,3,18,1] ∧ q25=[8,12,10] := by
  rcases p.2.2.2 with p | p | p | p | p
  · rcases p.1 with s | s
    · omega
    · exact ⟨s.2.1,p.2.1,s.2.2,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩
  · have q := p.2.2.2.2
    have bad : (11 : Nat)=10 ∨ 11=14 := by simpa only [q] using values
    exact False.elim ((by decide : ¬((11 : Nat)=10 ∨ 11=14)) bad)
  · rcases p.1 with s | s <;> omega
  · rcases p.1 with s | s <;> omega
  · rcases p.1 with s | s | s <;> omega

private theorem seven_selection (e f g h : Nat) (q22 q23 q24 q25 : List Nat)
    (p : Terminal21ThirteenLowFourth.Profile 7 e f g h q22 q23 q24 q25)
    (values : q25.getD 2 0=10 ∨ q25.getD 2 0=14) :
    e=0 ∧ g=1 ∧ q22=[18,11,6,15] ∧ q23=[16,11,8,12] ∧
      q24=[14,3,18,5] ∧ q25=[8,12,14] := by
  rcases p.2.2.2 with p | p | p | p | p
  · rcases p.1 with s | s <;> omega
  · rcases p.1 with s | s <;> omega
  · rcases p.1 with s | s
    · omega
    · exact ⟨s.2.1,p.2.1,s.2.2,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩
  · have q := p.2.2.2
    have bad : 15+g=10 ∨ 15+g=14 := by simpa only [q] using values
    omega
  · rcases p.1 with s | s | s <;> omega

private theorem eight_selection (e f g h : Nat) (q22 q23 q24 q25 : List Nat)
    (p : Terminal21ThirteenLowFourth.Profile 8 e f g h q22 q23 q24 q25)
    (values : q25.getD 2 0=10 ∨ q25.getD 2 0=14) :
    e=1 ∧ g=0 ∧ q22=[18,11,6,18] ∧ q23=[16,11,8,15] ∧
      q24=[14,3,18,10] ∧ q25=[8,12,10] := by
  have gb : g≤1 := p.2.1
  rcases p.2.2.2 with p | p | p | p | p
  · rcases p.1 with s | s <;> omega
  · rcases p.1 with s | s <;> omega
  · rcases p.1 with s | s <;> omega
  · rcases p.1 with s | s <;> omega
  · have q := p.2.2.2
    have choice : 10+g=10 ∨ 10+g=14 := by simpa only [q] using values
    have gz : g=0 := by omega
    rcases p.1 with s | s | s
    · omega
    · omega
    · exact ⟨s.2.1,gz,s.2.2,p.2.1,
        by simpa only [gz] using p.2.2.1,by simpa only [gz] using q⟩

theorem route_certificate (a b c d e f g h : Nat)
    (q18 q19 q20 q21 q22 q23 q24 q25 : List Nat)
    (first : Terminal17ElevenHighFifth.Profile 15 a b c d e q18 q19 q20 q21)
    (late : Terminal21ThirteenLowFourth.Profile (q21.getD 3 0)
      e f g h q22 q23 q24 q25)
    (values : q25.getD 2 0=10 ∨ q25.getD 2 0=14) :
    ∃ r : Fin 3, RouteData r a c e g q20 q21 q22 q23 q24 q25 := by
  rcases first.2.2.2 with p | p | p | p | p
  · rcases p.1 with s | s <;> omega
  · obtain ⟨choices,cc,_v19,v20,v21⟩ := p
    rcases choices with bad | s
    · omega
    · obtain ⟨ee,gg,v22,v23,v24,v25⟩ := six_selection e f g h q22 q23 q24 q25
        (by simpa only [v21] using late) values
      exact ⟨0,{
        source17 := s.2.1
        middle19 := cc
        inlet21 := ee
        inlet23 := gg
        row20 := v20
        row21 := v21
        row22 := v22
        row23 := v23
        row24 := v24
        row25 := v25 }⟩
  · obtain ⟨choices,cc,_v19,v20,v21⟩ := p
    rcases choices with bad | s
    · omega
    · obtain ⟨ee,gg,v22,v23,v24,v25⟩ := seven_selection e f g h q22 q23 q24 q25
        (by simpa only [v21] using late) values
      exact ⟨1,{
        source17 := s.2.1
        middle19 := cc
        inlet21 := ee
        inlet23 := gg
        row20 := v20
        row21 := v21
        row22 := v22
        row23 := v23
        row24 := v24
        row25 := v25 }⟩
  · obtain ⟨choices,cc,_ee,_v19,v20,v21⟩ := p
    rcases choices with bad | s
    · omega
    · obtain ⟨ee,gg,v22,v23,v24,v25⟩ := eight_selection e f g h q22 q23 q24 q25
        (by simpa only [v21] using late) values
      exact ⟨2,{
        source17 := s.2.1
        middle19 := cc
        inlet21 := ee
        inlet23 := gg
        row20 := v20
        row21 := v21
        row22 := v22
        row23 := v23
        row24 := v24
        row25 := v25 }⟩
  · rcases p.1 with s | s <;> omega

def tail22 (r : Fin 3) (t : Fin 19) (e : Fin 2) : List Nat :=
  (step 21 [9,5,13,6+r.val,t.val] e.val).take 5
def tail23 (r : Fin 3) (t : Fin 19) (e f : Fin 2) : List Nat :=
  (step 22 (tail22 r t e) f.val).take 5
def tail24 (r : Fin 3) (t : Fin 19) (e f g : Fin 2) : List Nat :=
  (step 23 (tail23 r t e f) g.val).take 5
def tail25 (r : Fin 3) (t : Fin 19) (e f g h : Fin 2) : List Nat :=
  (step 24 (tail24 r t e f g) h.val).take 4

def FourthValues (r : Fin 3) (w : Nat) : Prop :=
  if r.val=1 then w=11 ∨ w=13 ∨ w=15 ∨ w=17 ∨ w=18
  else w=1 ∨ w=3 ∨ w=5 ∨ w=7 ∨ w=8

def TailSelected (r t e f g h : Nat) : Prop :=
  (r=0 ∧
    ((g=1 ∧ ((t=2 ∧ e=1) ∨ (t=3 ∧ e=0) ∨ (t=3 ∧ e=1) ∨
      (t=4 ∧ e=0) ∨ (t=7 ∧ e=0) ∨ (t=7 ∧ e=1) ∨
      (t=8 ∧ e=0) ∨ (t=8 ∧ e=1))) ∨
     (t=9 ∧ e=0 ∧ g=0))) ∨
  (r=1 ∧
    ((g=1 ∧ ((t=3 ∧ e=0) ∨ (t=7 ∧ e=1) ∨
      (t=3 ∧ e=1) ∨ (t=8 ∧ e=0))) ∨
     (g=0 ∧ h=1 ∧ ((t=4 ∧ e=0) ∨ (t=8 ∧ e=1))))) ∨
  (r=2 ∧ g=0 ∧ h=1 ∧
    ((t=10 ∧ e=0) ∨ (e=1 ∧ f=1 ∧ (t=9 ∨ t=14))))

def TailGate (r : Fin 3) (t : Fin 19) (e f g h : Fin 2) : Prop :=
  (t.val+e.val)/10=cut21 r →
  ((tail23 r t e f).getD 4 0+g.val)/10=cut23 r →
  FourthValues r ((tail25 r t e f g h).getD 3 0) →
  TailSelected r.val t.val e.val f.val g.val h.val

set_option synthInstance.maxSize 4096 in
private noncomputable instance (r : Fin 3) (t : Fin 19) (e f g h : Fin 2) :
    Decidable (TailGate r t e f g h) := by
  unfold TailGate FourthValues TailSelected cut21 cut23
  infer_instance

private theorem cell_0_0 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (0 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_1 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (1 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_2 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (2 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_3 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (3 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_4 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (4 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_5 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (5 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_6 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (6 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_7 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (7 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_8 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (8 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_9 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (9 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_10 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (10 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_11 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (11 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_12 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (12 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_13 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (13 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_14 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (14 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_15 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (15 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_16 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (16 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_17 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (17 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_0_18 : ∀ e f g h : Fin 2,
    TailGate (0 : Fin 3) (18 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_0 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (0 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_1 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (1 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_2 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (2 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_3 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (3 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_4 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (4 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_5 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (5 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_6 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (6 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_7 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (7 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_8 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (8 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_9 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (9 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_10 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (10 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_11 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (11 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_12 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (12 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_13 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (13 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_14 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (14 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_15 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (15 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_16 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (16 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_17 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (17 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_1_18 : ∀ e f g h : Fin 2,
    TailGate (1 : Fin 3) (18 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_0 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (0 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_1 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (1 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_2 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (2 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_3 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (3 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_4 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (4 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_5 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (5 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_6 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (6 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_7 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (7 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_8 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (8 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_9 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (9 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_10 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (10 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_11 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (11 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_12 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (12 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_13 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (13 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_14 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (14 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_15 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (15 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_16 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (16 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_17 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (17 : Fin 19) e f g h := by
  decide +kernel

private theorem cell_2_18 : ∀ e f g h : Fin 2,
    TailGate (2 : Fin 3) (18 : Fin 19) e f g h := by
  decide +kernel

private theorem part_0 (t : Fin 19) (e f g h : Fin 2) :
    TailGate (0 : Fin 3) t e f g h := by
  rcases t with ⟨t,ht⟩
  have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_0_0 e f g h
  · exact cell_0_1 e f g h
  · exact cell_0_2 e f g h
  · exact cell_0_3 e f g h
  · exact cell_0_4 e f g h
  · exact cell_0_5 e f g h
  · exact cell_0_6 e f g h
  · exact cell_0_7 e f g h
  · exact cell_0_8 e f g h
  · exact cell_0_9 e f g h
  · exact cell_0_10 e f g h
  · exact cell_0_11 e f g h
  · exact cell_0_12 e f g h
  · exact cell_0_13 e f g h
  · exact cell_0_14 e f g h
  · exact cell_0_15 e f g h
  · exact cell_0_16 e f g h
  · exact cell_0_17 e f g h
  · exact cell_0_18 e f g h

private theorem part_1 (t : Fin 19) (e f g h : Fin 2) :
    TailGate (1 : Fin 3) t e f g h := by
  rcases t with ⟨t,ht⟩
  have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_1_0 e f g h
  · exact cell_1_1 e f g h
  · exact cell_1_2 e f g h
  · exact cell_1_3 e f g h
  · exact cell_1_4 e f g h
  · exact cell_1_5 e f g h
  · exact cell_1_6 e f g h
  · exact cell_1_7 e f g h
  · exact cell_1_8 e f g h
  · exact cell_1_9 e f g h
  · exact cell_1_10 e f g h
  · exact cell_1_11 e f g h
  · exact cell_1_12 e f g h
  · exact cell_1_13 e f g h
  · exact cell_1_14 e f g h
  · exact cell_1_15 e f g h
  · exact cell_1_16 e f g h
  · exact cell_1_17 e f g h
  · exact cell_1_18 e f g h

private theorem part_2 (t : Fin 19) (e f g h : Fin 2) :
    TailGate (2 : Fin 3) t e f g h := by
  rcases t with ⟨t,ht⟩
  have choices : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell_2_0 e f g h
  · exact cell_2_1 e f g h
  · exact cell_2_2 e f g h
  · exact cell_2_3 e f g h
  · exact cell_2_4 e f g h
  · exact cell_2_5 e f g h
  · exact cell_2_6 e f g h
  · exact cell_2_7 e f g h
  · exact cell_2_8 e f g h
  · exact cell_2_9 e f g h
  · exact cell_2_10 e f g h
  · exact cell_2_11 e f g h
  · exact cell_2_12 e f g h
  · exact cell_2_13 e f g h
  · exact cell_2_14 e f g h
  · exact cell_2_15 e f g h
  · exact cell_2_16 e f g h
  · exact cell_2_17 e f g h
  · exact cell_2_18 e f g h

theorem tail_certificate (r : Fin 3) (t : Fin 19) (e f g h : Fin 2) :
    TailGate r t e f g h := by
  have choices : r.val=0 ∨ r.val=1 ∨ r.val=2 := by omega
  rcases choices with z | o | two
  · have rr : r=0 := Fin.ext z
    subst r
    exact part_0 t e f g h
  · have rr : r=1 := Fin.ext o
    subst r
    exact part_1 t e f g h
  · have rr : r=2 := Fin.ext two
    subst r
    exact part_2 t e f g h

theorem ten_fourth_values (r : Fin 3) (hr : r.val≠1)
    (x a c h : Nat) (q26 q27 q28 q29 : List Nat)
    (p : Terminal25TenFull.Profile x a c h q26 q27 q28 q29) :
    FourthValues r x := by
  unfold FourthValues
  rw [if_neg hr]
  rcases p.2 with p | p | p | p | p | p <;> omega

theorem fourteen_fourth_values (r : Fin 3) (hr : r.val=1)
    (x a c d h : Nat) (q26 q27 q28 q29 : List Nat)
    (p : Terminal25OtherFourth.Profile 14 x a c d h q26 q27 q28 q29) :
    FourthValues r x := by
  unfold FourthValues
  rw [if_pos hr]
  rcases p with p | p
  · rcases p.2.2 with p | p | p | p | p | p <;> omega
  · omega

theorem fourteen_fifteen_cut (a c d h : Nat) (q26 q27 q28 q29 : List Nat)
    (p : Terminal25OtherFourth.Profile 14 15 a c d h q26 q27 q28 q29) : a=1 := by
  rcases p with p | p
  · rcases p.2.2 with p | p | p | p | p | p <;> omega
  · omega

theorem middle_three_inverse : ∀ z : Fin 19, ∀ d : Fin 2,
    (step 20 [12,15,9,3,13,z.val] d.val).take 5=[9,5,13,7,3] →
    z.val=9 ∧ d.val=0 := by
  decide +kernel

theorem middle_large_rows : ∀ f : Fin 2,
    tail24 1 4 0 f 0=[14,3,18,5,9] ∧
    tail25 1 4 0 f 0 1=[8,12,14,15] ∧
    tail24 1 8 1 f 0=[14,3,18,5,9] ∧
    tail25 1 8 1 f 0 1=[8,12,14,15] := by
  decide +kernel

#print axioms route_certificate
#print axioms tail_certificate
#print axioms ten_fourth_values
#print axioms fourteen_fourth_values
#print axioms fourteen_fifteen_cut
#print axioms middle_three_inverse
#print axioms middle_large_rows
end W20ScalarT240.Terminal17FifteenFuture
