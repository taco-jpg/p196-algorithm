import P196.W20ScalarT240.Terminal13SevenTenThirteenFifteenLateClosedAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenFourteenNinth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def late22 (t a : Nat) : List Nat :=
  (step 21 [9,5,13,7,8,6,7,t] a).take 8
def late23 (t a b : Nat) : List Nat := (step 22 (late22 t a) b).take 8

def Allowed21 (t a : Nat) : Prop := (t=4 ∧ a=1) ∨ t=5 ∨ t=6
def LateCases (t a c : Nat) : Prop :=
  (t=4 ∧ a=1) ∨ t=5 ∨ (t=6 ∧ (a=0 ∨ c=0))

private noncomputable instance (t a : Nat) : Decidable (Allowed21 t a) := by
  unfold Allowed21
  infer_instance
private noncomputable instance (t a c : Nat) : Decidable (LateCases t a c) := by
  unfold LateCases
  infer_instance

private theorem late_4 : ∀ a b c : Fin 2,
    (4+a.val)/10=0 →
    ((late23 4 a.val b.val).getD 7 0+c.val)/10=0 →
    LateCases 4 a.val c.val := by
  decide +kernel

private theorem late_5 : ∀ a b c : Fin 2,
    (5+a.val)/10=0 →
    ((late23 5 a.val b.val).getD 7 0+c.val)/10=0 →
    LateCases 5 a.val c.val := by
  decide +kernel

private theorem late_6 : ∀ a b c : Fin 2,
    (6+a.val)/10=0 →
    ((late23 6 a.val b.val).getD 7 0+c.val)/10=0 →
    LateCases 6 a.val c.val := by
  decide +kernel

private theorem late_7 : ∀ a b c : Fin 2,
    (7+a.val)/10=0 →
    ((late23 7 a.val b.val).getD 7 0+c.val)/10=0 →
    LateCases 7 a.val c.val := by
  decide +kernel

private theorem late_8 : ∀ a b c : Fin 2,
    (8+a.val)/10=0 →
    ((late23 8 a.val b.val).getD 7 0+c.val)/10=0 →
    LateCases 8 a.val c.val := by
  decide +kernel

private theorem late_9 : ∀ a b c : Fin 2,
    (9+a.val)/10=0 →
    ((late23 9 a.val b.val).getD 7 0+c.val)/10=0 →
    LateCases 9 a.val c.val := by
  decide +kernel

theorem late_certificate (t : Fin 19) (a b c : Fin 2)
    (lower : 4≤t.val) (gate21 : (t.val+a.val)/10=0)
    (gate23 : ((late23 t.val a.val b.val).getD 7 0+c.val)/10=0) :
    LateCases t.val a.val c.val := by
  have tt : t.val=4 ∨ t.val=5 ∨ t.val=6 ∨ t.val=7 ∨ t.val=8 ∨ t.val=9 := by omega
  rcases tt with ht | ht | ht | ht | ht | ht
  · simpa only [ht] using late_4 a b c
      (by simpa only [ht] using gate21)
      (by simpa only [ht] using gate23)
  · simpa only [ht] using late_5 a b c
      (by simpa only [ht] using gate21)
      (by simpa only [ht] using gate23)
  · simpa only [ht] using late_6 a b c
      (by simpa only [ht] using gate21)
      (by simpa only [ht] using gate23)
  · simpa only [ht] using late_7 a b c
      (by simpa only [ht] using gate21)
      (by simpa only [ht] using gate23)
  · simpa only [ht] using late_8 a b c
      (by simpa only [ht] using gate21)
      (by simpa only [ht] using gate23)
  · simpa only [ht] using late_9 a b c
      (by simpa only [ht] using gate21)
      (by simpa only [ht] using gate23)

theorem late_allowed (t a c : Nat) (h : LateCases t a c) : Allowed21 t a := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h.1)

theorem late_six_high_control :
    (6+1)/10=0 ∧ (late23 6 1 0).getD 7 0=9 ∧
    ((late23 6 1 0).getD 7 0+0)/10=0 := by
  decide +kernel

def early18 (z a : Nat) : List Nat :=
  (step 17 [10,7,6,8,11,13,17,14,z] a).take 9
def early19 (z a b : Nat) : List Nat := (step 18 (early18 z a) b).take 9
def early20 (z a b c : Nat) : List Nat := (step 19 (early19 z a b) c).take 9
def early21 (z a b c d : Nat) : List Nat := (step 20 (early20 z a b c) d).take 8

def NinthCases (z a b c d t : Nat) : Prop :=
  (z=1 ∧ a=1 ∧ c=1 ∧ t=4+d) ∨
  (z=2 ∧ a=0 ∧ c=0 ∧ t=6) ∨
  ((z=4 ∨ z=9) ∧ a=0 ∧ b=0 ∧ c=1 ∧ t=4+d)

def EarlyGate (z : Fin 10) (a b c d e : Fin 2) : Prop :=
  (z.val+a.val)/10=0 →
  ((early18 z.val a.val).getD 8 0+b.val)/10=0 →
  ((early19 z.val a.val b.val).getD 8 0+c.val)/10=1 →
  ((early21 z.val a.val b.val c.val d.val).getD 7 0+e.val)/10=0 →
  4≤(early21 z.val a.val b.val c.val d.val).getD 7 0 ∧
    (Allowed21 ((early21 z.val a.val b.val c.val d.val).getD 7 0) e.val →
      NinthCases z.val a.val b.val c.val d.val
        ((early21 z.val a.val b.val c.val d.val).getD 7 0))

set_option synthInstance.maxSize 16384 in
private noncomputable instance (z : Fin 10) (a b c d e : Fin 2) :
    Decidable (EarlyGate z a b c d e) := by
  unfold EarlyGate Allowed21 NinthCases
  infer_instance

private theorem early_0 : ∀ a b c d e : Fin 2, EarlyGate 0 a b c d e := by
  decide +kernel

private theorem early_1 : ∀ a b c d e : Fin 2, EarlyGate 1 a b c d e := by
  decide +kernel

private theorem early_2 : ∀ a b c d e : Fin 2, EarlyGate 2 a b c d e := by
  decide +kernel

private theorem early_3 : ∀ a b c d e : Fin 2, EarlyGate 3 a b c d e := by
  decide +kernel

private theorem early_4 : ∀ a b c d e : Fin 2, EarlyGate 4 a b c d e := by
  decide +kernel

private theorem early_5 : ∀ a b c d e : Fin 2, EarlyGate 5 a b c d e := by
  decide +kernel

private theorem early_6 : ∀ a b c d e : Fin 2, EarlyGate 6 a b c d e := by
  decide +kernel

private theorem early_7 : ∀ a b c d e : Fin 2, EarlyGate 7 a b c d e := by
  decide +kernel

private theorem early_8 : ∀ a b c d e : Fin 2, EarlyGate 8 a b c d e := by
  decide +kernel

private theorem early_9 : ∀ a b c d e : Fin 2, EarlyGate 9 a b c d e := by
  decide +kernel

theorem early_certificate (z : Fin 10) (a b c d e : Fin 2) : EarlyGate z a b c d e := by
  rcases z with ⟨z,hz⟩
  have zz : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5 ∨ z=6 ∨ z=7 ∨ z=8 ∨ z=9 := by omega
  rcases zz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact early_0 a b c d e
  · exact early_1 a b c d e
  · exact early_2 a b c d e
  · exact early_3 a b c d e
  · exact early_4 a b c d e
  · exact early_5 a b c d e
  · exact early_6 a b c d e
  · exact early_7 a b c d e
  · exact early_8 a b c d e
  · exact early_9 a b c d e

theorem ninth_nine_rows :
    (early19 9 0 0).getD 7 0=6 ∧
    (early19 9 0 0).getD 8 0=9 ∧
    (early20 9 0 0 1).getD 7 0=14 ∧
    (early20 9 0 0 1).getD 8 0=9 := by
  decide +kernel

theorem ninth_lower_select (z a b c d t : Nat)
    (lower : 5≤z) (h : NinthCases z a b c d t) :
    z=9 ∧ a=0 ∧ b=0 ∧ c=1 ∧ t=4+d := by
  rcases h with h | h | h
  · omega
  · omega
  · rcases h.1 with h4 | h9
    · omega
    · exact ⟨h9,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

def source14 (i z a : Nat) : List Nat :=
  (step 13 [8,6,6,8,7,10,8,9,11+2*i,z] a).take 10
def source15 (i z a b : Nat) : List Nat := (step 14 (source14 i z a) b).take 10
def source16 (i z a b c : Nat) : List Nat := (step 15 (source15 i z a b) c).take 10
def source17 (i z a b c d : Nat) : List Nat := (step 16 (source16 i z a b c) d).take 9

private theorem source_9 : ∀ i a b c d : Fin 2,
    (9+a.val)/10=1 →
    ((source15 i.val 9 a.val b.val).getD 9 0+c.val)/10=i.val →
    5≤(source17 i.val 9 a.val b.val c.val d.val).getD 8 0 := by
  decide +kernel

private theorem source_10 : ∀ i a b c d : Fin 2,
    (10+a.val)/10=1 →
    ((source15 i.val 10 a.val b.val).getD 9 0+c.val)/10=i.val →
    5≤(source17 i.val 10 a.val b.val c.val d.val).getD 8 0 := by
  decide +kernel

private theorem source_11 : ∀ i a b c d : Fin 2,
    (11+a.val)/10=1 →
    ((source15 i.val 11 a.val b.val).getD 9 0+c.val)/10=i.val →
    5≤(source17 i.val 11 a.val b.val c.val d.val).getD 8 0 := by
  decide +kernel

private theorem source_12 : ∀ i a b c d : Fin 2,
    (12+a.val)/10=1 →
    ((source15 i.val 12 a.val b.val).getD 9 0+c.val)/10=i.val →
    5≤(source17 i.val 12 a.val b.val c.val d.val).getD 8 0 := by
  decide +kernel

private theorem source_13 : ∀ i a b c d : Fin 2,
    (13+a.val)/10=1 →
    ((source15 i.val 13 a.val b.val).getD 9 0+c.val)/10=i.val →
    5≤(source17 i.val 13 a.val b.val c.val d.val).getD 8 0 := by
  decide +kernel

private theorem source_14 : ∀ i a b c d : Fin 2,
    (14+a.val)/10=1 →
    ((source15 i.val 14 a.val b.val).getD 9 0+c.val)/10=i.val →
    5≤(source17 i.val 14 a.val b.val c.val d.val).getD 8 0 := by
  decide +kernel

private theorem source_15 : ∀ i a b c d : Fin 2,
    (15+a.val)/10=1 →
    ((source15 i.val 15 a.val b.val).getD 9 0+c.val)/10=i.val →
    5≤(source17 i.val 15 a.val b.val c.val d.val).getD 8 0 := by
  decide +kernel

private theorem source_16 : ∀ i a b c d : Fin 2,
    (16+a.val)/10=1 →
    ((source15 i.val 16 a.val b.val).getD 9 0+c.val)/10=i.val →
    5≤(source17 i.val 16 a.val b.val c.val d.val).getD 8 0 := by
  decide +kernel

private theorem source_17 : ∀ i a b c d : Fin 2,
    (17+a.val)/10=1 →
    ((source15 i.val 17 a.val b.val).getD 9 0+c.val)/10=i.val →
    5≤(source17 i.val 17 a.val b.val c.val d.val).getD 8 0 := by
  decide +kernel

private theorem source_18 : ∀ i a b c d : Fin 2,
    (18+a.val)/10=1 →
    ((source15 i.val 18 a.val b.val).getD 9 0+c.val)/10=i.val →
    5≤(source17 i.val 18 a.val b.val c.val d.val).getD 8 0 := by
  decide +kernel

theorem source_lower (i : Fin 2) (z : Fin 19) (a b c d : Fin 2)
    (gate13 : (z.val+a.val)/10=1)
    (gate15 : ((source15 i.val z.val a.val b.val).getD 9 0+c.val)/10=i.val) :
    5≤(source17 i.val z.val a.val b.val c.val d.val).getD 8 0 := by
  have zz : z.val=9 ∨ z.val=10 ∨ z.val=11 ∨ z.val=12 ∨ z.val=13 ∨ z.val=14 ∨ z.val=15 ∨ z.val=16 ∨ z.val=17 ∨ z.val=18 := by omega
  rcases zz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · simpa only [hz] using source_9 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
  · simpa only [hz] using source_10 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
  · simpa only [hz] using source_11 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
  · simpa only [hz] using source_12 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
  · simpa only [hz] using source_13 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
  · simpa only [hz] using source_14 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
  · simpa only [hz] using source_15 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
  · simpa only [hz] using source_16 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
  · simpa only [hz] using source_17 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
  · simpa only [hz] using source_18 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)

#print axioms late_certificate
#print axioms late_allowed
#print axioms late_six_high_control
#print axioms early_certificate
#print axioms ninth_nine_rows
#print axioms ninth_lower_select
#print axioms source_lower
end W20ScalarT240.Terminal13SevenTenThirteenFourteenNinth
