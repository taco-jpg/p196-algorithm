import P196.W20ScalarT240.Terminal13SevenTenThirteenFourFiveReturnAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenTwentyOneFourClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def late22 (y a : Nat) : List Nat :=
  (step 21 [9,5,13,7,8,6,7,4,y] a).take 9
def late23 (y a b : Nat) : List Nat := (step 22 (late22 y a) b).take 9
def late24 (y a b c : Nat) : List Nat := (step 23 (late23 y a b) c).take 9
def late25 (y a b c d : Nat) : List Nat := (step 24 (late24 y a b c) d).take 8

def LateCases (y a c D t e : Nat) : Prop :=
  (y=16 ∧ a=1 ∧ c=0 ∧ D=0 ∧ t=9 ∧ e=1) ∨
  (y=18 ∧ a=1 ∧ c=1 ∧ D=1 ∧ t=9 ∧ e=1)

private noncomputable instance (y a c D t e : Nat) :
    Decidable (LateCases y a c D t e) := by
  unfold LateCases
  infer_instance

def LateGate (y : Nat) (a b c d e D : Fin 2) : Prop :=
  (y+a.val)/10=1 →
  ((late22 y a.val).getD 8 0+b.val)/10=1 →
  ((late23 y a.val b.val).getD 8 0+c.val)/10=0 →
  ((late24 y a.val b.val c.val).getD 8 0+d.val)/10=D.val →
  ((late25 y a.val b.val c.val d.val).getD 7 0+e.val)/10=1 →
  LateCases y a.val c.val D.val
    ((late25 y a.val b.val c.val d.val).getD 7 0) e.val

set_option synthInstance.maxSize 4096 in
private noncomputable instance (y : Nat) (a b c d e D : Fin 2) :
    Decidable (LateGate y a b c d e D) := by
  unfold LateGate
  infer_instance

private theorem late_9 : ∀ a b c d e D : Fin 2,
    LateGate 9 a b c d e D := by
  decide +kernel

private theorem late_10 : ∀ a b c d e D : Fin 2,
    LateGate 10 a b c d e D := by
  decide +kernel

private theorem late_11 : ∀ a b c d e D : Fin 2,
    LateGate 11 a b c d e D := by
  decide +kernel

private theorem late_12 : ∀ a b c d e D : Fin 2,
    LateGate 12 a b c d e D := by
  decide +kernel

private theorem late_13 : ∀ a b c d e D : Fin 2,
    LateGate 13 a b c d e D := by
  decide +kernel

private theorem late_14 : ∀ a b c d e D : Fin 2,
    LateGate 14 a b c d e D := by
  decide +kernel

private theorem late_15 : ∀ a b c d e D : Fin 2,
    LateGate 15 a b c d e D := by
  decide +kernel

private theorem late_16 : ∀ a b c d e D : Fin 2,
    LateGate 16 a b c d e D := by
  decide +kernel

private theorem late_17 : ∀ a b c d e D : Fin 2,
    LateGate 17 a b c d e D := by
  decide +kernel

private theorem late_18 : ∀ a b c d e D : Fin 2,
    LateGate 18 a b c d e D := by
  decide +kernel

theorem late_certificate (y : Fin 19) (a b c d e D : Fin 2)
    (gate21 : (y.val+a.val)/10=1)
    (gate22 : ((late22 y.val a.val).getD 8 0+b.val)/10=1)
    (gate23 : ((late23 y.val a.val b.val).getD 8 0+c.val)/10=0)
    (gate24 : ((late24 y.val a.val b.val c.val).getD 8 0+d.val)/10=D.val)
    (gate25 : ((late25 y.val a.val b.val c.val d.val).getD 7 0+e.val)/10=1) :
    LateCases y.val a.val c.val D.val
      ((late25 y.val a.val b.val c.val d.val).getD 7 0) e.val := by
  have ya:=a.isLt
  have yb:=y.isLt
  have yy : y.val=9 ∨ y.val=10 ∨ y.val=11 ∨ y.val=12 ∨ y.val=13 ∨ y.val=14 ∨ y.val=15 ∨ y.val=16 ∨ y.val=17 ∨ y.val=18 := by omega
  rcases yy with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy
  · simpa only [hy] using late_9 a b c d e D
      (by simpa only [hy] using gate21)
      (by simpa only [hy] using gate22)
      (by simpa only [hy] using gate23)
      (by simpa only [hy] using gate24)
      (by simpa only [hy] using gate25)
  · simpa only [hy] using late_10 a b c d e D
      (by simpa only [hy] using gate21)
      (by simpa only [hy] using gate22)
      (by simpa only [hy] using gate23)
      (by simpa only [hy] using gate24)
      (by simpa only [hy] using gate25)
  · simpa only [hy] using late_11 a b c d e D
      (by simpa only [hy] using gate21)
      (by simpa only [hy] using gate22)
      (by simpa only [hy] using gate23)
      (by simpa only [hy] using gate24)
      (by simpa only [hy] using gate25)
  · simpa only [hy] using late_12 a b c d e D
      (by simpa only [hy] using gate21)
      (by simpa only [hy] using gate22)
      (by simpa only [hy] using gate23)
      (by simpa only [hy] using gate24)
      (by simpa only [hy] using gate25)
  · simpa only [hy] using late_13 a b c d e D
      (by simpa only [hy] using gate21)
      (by simpa only [hy] using gate22)
      (by simpa only [hy] using gate23)
      (by simpa only [hy] using gate24)
      (by simpa only [hy] using gate25)
  · simpa only [hy] using late_14 a b c d e D
      (by simpa only [hy] using gate21)
      (by simpa only [hy] using gate22)
      (by simpa only [hy] using gate23)
      (by simpa only [hy] using gate24)
      (by simpa only [hy] using gate25)
  · simpa only [hy] using late_15 a b c d e D
      (by simpa only [hy] using gate21)
      (by simpa only [hy] using gate22)
      (by simpa only [hy] using gate23)
      (by simpa only [hy] using gate24)
      (by simpa only [hy] using gate25)
  · simpa only [hy] using late_16 a b c d e D
      (by simpa only [hy] using gate21)
      (by simpa only [hy] using gate22)
      (by simpa only [hy] using gate23)
      (by simpa only [hy] using gate24)
      (by simpa only [hy] using gate25)
  · simpa only [hy] using late_17 a b c d e D
      (by simpa only [hy] using gate21)
      (by simpa only [hy] using gate22)
      (by simpa only [hy] using gate23)
      (by simpa only [hy] using gate24)
      (by simpa only [hy] using gate25)
  · simpa only [hy] using late_18 a b c d e D
      (by simpa only [hy] using gate21)
      (by simpa only [hy] using gate22)
      (by simpa only [hy] using gate23)
      (by simpa only [hy] using gate24)
      (by simpa only [hy] using gate25)

theorem late_values (y a c D t e : Nat) (h : LateCases y a c D t e) :
    (y=16 ∨ y=18) ∧ a=1 ∧ t=9 ∧ e=1 := by
  rcases h with h | h
  · exact ⟨Or.inl h.1,h.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
  · exact ⟨Or.inr h.1,h.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

def early18 (x a : Nat) : List Nat :=
  (step 17 [10,7,6,8,11,13,17,14,9,x] a).take 10
def early19 (x a b : Nat) : List Nat := (step 18 (early18 x a) b).take 10
def early20 (x a b c : Nat) : List Nat := (step 19 (early19 x a b) c).take 10
def early21 (x a b c d : Nat) : List Nat := (step 20 (early20 x a b c) d).take 9

def EarlyGate (x : Nat) (a b c d : Fin 2) : Prop :=
  (x+a.val)/10=0 →
  ((early18 x a.val).getD 9 0+b.val)/10=0 →
  ((early19 x a.val b.val).getD 9 0+c.val)/10=1 →
  ((early20 x a.val b.val c.val).getD 9 0+d.val)/10=0 →
  ((early21 x a.val b.val c.val d.val).getD 8 0=16 ∨
    (early21 x a.val b.val c.val d.val).getD 8 0=18) →
  x=1 ∧ c.val=0

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Nat) (a b c d : Fin 2) :
    Decidable (EarlyGate x a b c d) := by
  unfold EarlyGate
  infer_instance

private theorem early_0 : ∀ a b c d : Fin 2, EarlyGate 0 a b c d := by
  decide +kernel

private theorem early_1 : ∀ a b c d : Fin 2, EarlyGate 1 a b c d := by
  decide +kernel

private theorem early_2 : ∀ a b c d : Fin 2, EarlyGate 2 a b c d := by
  decide +kernel

private theorem early_3 : ∀ a b c d : Fin 2, EarlyGate 3 a b c d := by
  decide +kernel

private theorem early_4 : ∀ a b c d : Fin 2, EarlyGate 4 a b c d := by
  decide +kernel

private theorem early_5 : ∀ a b c d : Fin 2, EarlyGate 5 a b c d := by
  decide +kernel

private theorem early_6 : ∀ a b c d : Fin 2, EarlyGate 6 a b c d := by
  decide +kernel

private theorem early_7 : ∀ a b c d : Fin 2, EarlyGate 7 a b c d := by
  decide +kernel

private theorem early_8 : ∀ a b c d : Fin 2, EarlyGate 8 a b c d := by
  decide +kernel

private theorem early_9 : ∀ a b c d : Fin 2, EarlyGate 9 a b c d := by
  decide +kernel

theorem early_certificate (x : Fin 19) (a b c d : Fin 2)
    (gate17 : (x.val+a.val)/10=0)
    (gate18 : ((early18 x.val a.val).getD 9 0+b.val)/10=0)
    (gate19 : ((early19 x.val a.val b.val).getD 9 0+c.val)/10=1)
    (gate20 : ((early20 x.val a.val b.val c.val).getD 9 0+d.val)/10=0)
    (target : (early21 x.val a.val b.val c.val d.val).getD 8 0=16 ∨
      (early21 x.val a.val b.val c.val d.val).getD 8 0=18) :
    x.val=1 ∧ c.val=0 := by
  have xb:=x.isLt
  have xx : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 := by omega
  rcases xx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
  · simpa only [hx] using early_0 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)
      (by simpa only [hx] using target)
  · simpa only [hx] using early_1 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)
      (by simpa only [hx] using target)
  · simpa only [hx] using early_2 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)
      (by simpa only [hx] using target)
  · simpa only [hx] using early_3 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)
      (by simpa only [hx] using target)
  · simpa only [hx] using early_4 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)
      (by simpa only [hx] using target)
  · simpa only [hx] using early_5 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)
      (by simpa only [hx] using target)
  · simpa only [hx] using early_6 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)
      (by simpa only [hx] using target)
  · simpa only [hx] using early_7 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)
      (by simpa only [hx] using target)
  · simpa only [hx] using early_8 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)
      (by simpa only [hx] using target)
  · simpa only [hx] using early_9 a b c d
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate18)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using gate20)
      (by simpa only [hx] using target)

def SourceGate (z : Nat) (i a b c d : Fin 2) : Prop :=
  (z+a.val)/10=1 →
  ((Terminal13SevenTenThirteenFourteenNinth.source15 i.val z a.val b.val).getD 9 0+c.val)/10=i.val →
  (Terminal13SevenTenThirteenFourteenNinth.source17 i.val z a.val b.val c.val d.val).getD 8 0=9 →
  (Terminal13SevenTenThirteenFourteenNinth.source16 i.val z a.val b.val c.val).getD 9 0=3 ∨
    (Terminal13SevenTenThirteenFourteenNinth.source16 i.val z a.val b.val c.val).getD 9 0=12

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z : Nat) (i a b c d : Fin 2) :
    Decidable (SourceGate z i a b c d) := by
  unfold SourceGate
  infer_instance

private theorem source_9 : ∀ i a b c d : Fin 2, SourceGate 9 i a b c d := by
  decide +kernel

private theorem source_10 : ∀ i a b c d : Fin 2, SourceGate 10 i a b c d := by
  decide +kernel

private theorem source_11 : ∀ i a b c d : Fin 2, SourceGate 11 i a b c d := by
  decide +kernel

private theorem source_12 : ∀ i a b c d : Fin 2, SourceGate 12 i a b c d := by
  decide +kernel

private theorem source_13 : ∀ i a b c d : Fin 2, SourceGate 13 i a b c d := by
  decide +kernel

private theorem source_14 : ∀ i a b c d : Fin 2, SourceGate 14 i a b c d := by
  decide +kernel

private theorem source_15 : ∀ i a b c d : Fin 2, SourceGate 15 i a b c d := by
  decide +kernel

private theorem source_16 : ∀ i a b c d : Fin 2, SourceGate 16 i a b c d := by
  decide +kernel

private theorem source_17 : ∀ i a b c d : Fin 2, SourceGate 17 i a b c d := by
  decide +kernel

private theorem source_18 : ∀ i a b c d : Fin 2, SourceGate 18 i a b c d := by
  decide +kernel

theorem source_tenth_values (i : Fin 2) (z : Fin 19) (a b c d : Fin 2)
    (gate13 : (z.val+a.val)/10=1)
    (gate15 : ((Terminal13SevenTenThirteenFourteenNinth.source15 i.val z.val a.val b.val).getD 9 0+c.val)/10=i.val)
    (target : (Terminal13SevenTenThirteenFourteenNinth.source17 i.val z.val a.val b.val c.val d.val).getD 8 0=9) :
    (Terminal13SevenTenThirteenFourteenNinth.source16 i.val z.val a.val b.val c.val).getD 9 0=3 ∨
      (Terminal13SevenTenThirteenFourteenNinth.source16 i.val z.val a.val b.val c.val).getD 9 0=12 := by
  have aa:=a.isLt
  have zb:=z.isLt
  have zz : z.val=9 ∨ z.val=10 ∨ z.val=11 ∨ z.val=12 ∨ z.val=13 ∨ z.val=14 ∨ z.val=15 ∨ z.val=16 ∨ z.val=17 ∨ z.val=18 := by omega
  rcases zz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · simpa only [hz] using source_9 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_10 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_11 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_12 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_13 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_14 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_15 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_16 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_17 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)
  · simpa only [hz] using source_18 i a b c d
      (by simpa only [hz] using gate13)
      (by simpa only [hz] using gate15)
      (by simpa only [hz] using target)

#print axioms late_certificate
#print axioms late_values
#print axioms early_certificate
#print axioms source_tenth_values
end W20ScalarT240.Terminal13SevenTenThirteenTwentyOneFourClosed
