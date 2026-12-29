import P196.W20ScalarT240.Terminal25OtherFourthAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenEighteenReturn
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 : List Nat := (step 17 [10,7,6,8,11,13,18,9] 0).take 8
def row19 (f : Nat) : List Nat := (step 18 row18 f).take 8
def row20 (f g : Nat) : List Nat := (step 19 (row19 f) g).take 8
def row21 (f g h : Nat) : List Nat := (step 20 (row20 f g) h).take 7
def source21 (f g : Nat) : List Nat := [9,5,13,7,8,8,10+2*f+g]

def EarlyRows (f g h : Nat) : Prop :=
  row18=[1,15,12,17,3,8,17,9] ∧
  row19 f=[6,7,9,11,11,11,16,7+f] ∧
  row20 f g=[12,15,9,3,4,4,13,15+2*f+g] ∧
  row21 f g h=source21 f g

set_option synthInstance.maxSize 16384 in
private noncomputable instance (f g h : Nat) : Decidable (EarlyRows f g h) := by
  unfold EarlyRows
  infer_instance

private theorem early_0_0 : ∀ h : Fin 2, EarlyRows 0 0 h.val := by
  decide +kernel

private theorem early_0_1 : ∀ h : Fin 2, EarlyRows 0 1 h.val := by
  decide +kernel

private theorem early_1_0 : ∀ h : Fin 2, EarlyRows 1 0 h.val := by
  decide +kernel

private theorem early_1_1 : ∀ h : Fin 2, EarlyRows 1 1 h.val := by
  decide +kernel

theorem early_certificate (f g h : Fin 2) : EarlyRows f.val g.val h.val := by
  have fs : f.val=0 ∨ f.val=1 := by omega
  have gs : g.val=0 ∨ g.val=1 := by omega
  rcases fs with hf | hf <;> rcases gs with hg | hg
  · simpa only [hf,hg] using early_0_0 h
  · simpa only [hf,hg] using early_0_1 h
  · simpa only [hf,hg] using early_1_0 h
  · simpa only [hf,hg] using early_1_1 h

def middle22 (f g i : Nat) : List Nat := (step 21 (source21 f g) i).take 7
def middle23 (f g i j : Nat) : List Nat := (step 22 (middle22 f g i) j).take 7
def middle24 (f g i j k : Nat) : List Nat := (step 23 (middle23 f g i j) k).take 7
def middle25 (f g i j k l : Nat) : List Nat := (step 24 (middle24 f g i j k) l).take 6

def u22 (f g i : Nat) : Nat := 4*f+2*g+i
def v23 (f g i : Nat) : Nat := 8+4*f+2*g+i
def q23 (f g i k : Nat) : Nat := (v23 f g i+k)/10
def w24 (f g i k : Nat) : Nat := (v23 f g i+1)%10+(v23 f g i+k)%10
def t25 (f g i k l : Nat) : Nat :=
  (w24 f g i k+1)%10+1+q23 f g i k+(w24 f g i k+l)/10

def MiddleRows (f g i j k l : Nat) : Prop :=
  middle22 f g i=[18,11,6,15,16,17,u22 f g i] ∧
  middle23 f g i j=[16,11,8,12,13,15,v23 f g i] ∧
  middle24 f g i j k=[14,3,18,5,8,11+q23 f g i k,w24 f g i k] ∧
  middle25 f g i j k l=[8,12,14,13,10+q23 f g i k,t25 f g i k l]

set_option synthInstance.maxSize 16384 in
private noncomputable instance (f g i j k l : Nat) : Decidable (MiddleRows f g i j k l) := by
  unfold MiddleRows
  infer_instance

private theorem middle_0_0_0 : ∀ j k l : Fin 2,
    MiddleRows 0 0 0 j.val k.val l.val := by
  decide +kernel

private theorem middle_0_0_1 : ∀ j k l : Fin 2,
    MiddleRows 0 0 1 j.val k.val l.val := by
  decide +kernel

private theorem middle_0_1_0 : ∀ j k l : Fin 2,
    MiddleRows 0 1 0 j.val k.val l.val := by
  decide +kernel

private theorem middle_0_1_1 : ∀ j k l : Fin 2,
    MiddleRows 0 1 1 j.val k.val l.val := by
  decide +kernel

private theorem middle_1_0_0 : ∀ j k l : Fin 2,
    MiddleRows 1 0 0 j.val k.val l.val := by
  decide +kernel

private theorem middle_1_0_1 : ∀ j k l : Fin 2,
    MiddleRows 1 0 1 j.val k.val l.val := by
  decide +kernel

private theorem middle_1_1_0 : ∀ j k l : Fin 2,
    MiddleRows 1 1 0 j.val k.val l.val := by
  decide +kernel

private theorem middle_1_1_1 : ∀ j k l : Fin 2,
    MiddleRows 1 1 1 j.val k.val l.val := by
  decide +kernel

theorem middle_certificate (f g i j k l : Fin 2) :
    MiddleRows f.val g.val i.val j.val k.val l.val := by
  have fs : f.val=0 ∨ f.val=1 := by omega
  have gs : g.val=0 ∨ g.val=1 := by omega
  have ics : i.val=0 ∨ i.val=1 := by omega
  rcases fs with hf | hf <;> rcases gs with hg | hg <;> rcases ics with hi | hi
  · simpa only [hf,hg,hi] using middle_0_0_0 j k l
  · simpa only [hf,hg,hi] using middle_0_0_1 j k l
  · simpa only [hf,hg,hi] using middle_0_1_0 j k l
  · simpa only [hf,hg,hi] using middle_0_1_1 j k l
  · simpa only [hf,hg,hi] using middle_1_0_0 j k l
  · simpa only [hf,hg,hi] using middle_1_0_1 j k l
  · simpa only [hf,hg,hi] using middle_1_1_0 j k l
  · simpa only [hf,hg,hi] using middle_1_1_1 j k l

theorem profile_selected (c d h : Nat) (q26 q27 q28 q29 : List Nat)
    (p : Terminal25OtherFourth.Profile 14 13 1 c d h q26 q27 q28 q29) :
    c=0 ∧ h=1 ∧ q26=[17,5,10,8] ∧ q27=[14,13,6,9] ∧
      q28=[9,7,13,18] ∧ q29=[17,11,13] := by
  rcases p with low | high
  · rcases low.2.2 with p | p | p | p | p | p
    · omega
    · omega
    · obtain ⟨_,_,hc,h26,h27,h28,h29⟩ := p
      exact ⟨hc,low.2.1,h26,h27,h28,h29⟩
    · omega
    · omega
    · omega
  · omega

def exit26 (q a : Nat) : List Nat :=
  (step 25 [8,12,14,13,10+q] a).take 5
def exit27 (q a b : Nat) : List Nat := (step 26 (exit26 q a) b).take 5

private theorem exit_0 : ∀ a b c : Fin 2,
    ((exit27 0 a.val b.val).getD 4 0+c.val)/10=0 →
    exit26 0 a.val=[17,5,10,8,1+a.val] ∧
    exit27 0 a.val b.val=[14,13,6,9,9+a.val] ∧ a.val=0 ∧ c.val=0 := by
  decide +kernel

private theorem exit_1 : ∀ a b c : Fin 2,
    ((exit27 1 a.val b.val).getD 4 0+c.val)/10=0 → False := by
  decide +kernel

theorem exit_certificate (q : Nat) (qb : q≤1) (a b c : Fin 2)
    (gate : ((exit27 q a.val b.val).getD 4 0+c.val)/10=0) :
    q=0 ∧ a.val=0 ∧ c.val=0 ∧
      exit26 q a.val=[17,5,10,8,1] ∧ exit27 q a.val b.val=[14,13,6,9,9] := by
  have qs : q=0 ∨ q=1 := by omega
  rcases qs with rfl | rfl
  · obtain ⟨h26,h27,ha,hc⟩ := exit_0 a b c gate
    refine ⟨rfl,ha,hc,?_,?_⟩
    · simpa only [ha,Nat.add_zero] using h26
    · simpa only [ha,Nat.add_zero] using h27
  · exact False.elim (exit_1 a b c gate)

theorem middle_select : ∀ f g i k l m : Fin 2,
    q23 f.val g.val i.val k.val=0 →
    (t25 f.val g.val i.val k.val l.val+m.val)/10=0 →
    f.val=0 ∧ g.val=0 ∧ i.val=1 ∧ k.val=0 := by
  unfold q23 t25 w24 v23
  decide +kernel

theorem selected_middle_rows : ∀ j l : Fin 2,
    middle22 0 0 1=[18,11,6,15,16,17,1] ∧
    middle23 0 0 1 j.val=[16,11,8,12,13,15,9] ∧
    middle24 0 0 1 j.val 0=[14,3,18,5,8,11,9] ∧
    middle25 0 0 1 j.val 0 l.val=[8,12,14,13,10,1+l.val] := by
  decide +kernel

#print axioms early_certificate
#print axioms middle_certificate
#print axioms profile_selected
#print axioms exit_certificate
#print axioms middle_select
#print axioms selected_middle_rows
end W20ScalarT240.Terminal13SevenTenThirteenEighteenReturn
