import P196.W20ScalarT240.Terminal13SevenTenThirteenSeventeenAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenNineHighEarly
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def late22 (t a : Nat) : List Nat :=
  (step 21 [9,5,13,7,8,6,t] a).take 7
def late23 (t a b : Nat) : List Nat := (step 22 (late22 t a) b).take 7
def late24 (t a b c : Nat) : List Nat := (step 23 (late23 t a b) c).take 7
def late25 (t a b c d : Nat) : List Nat := (step 24 (late24 t a b c) d).take 6

def LateCases (t a b c : Nat) : Prop :=
  (t=0 ∧ a=0 ∧ c=1) ∨
  (t=4 ∧ a=1 ∧ b=1 ∧ c=1) ∨
  (t=2 ∧ a=1 ∧ c=0) ∨
  (t=7 ∧ a=0 ∧ c=0)

def Allowed21 (t a : Nat) : Prop :=
  (t=0 ∧ a=0) ∨ (t=4 ∧ a=1) ∨
  (t=2 ∧ a=1) ∨ (t=7 ∧ a=0)

set_option synthInstance.maxSize 16384 in
private noncomputable instance (t a b c : Nat) : Decidable (LateCases t a b c) := by
  unfold LateCases
  infer_instance

set_option synthInstance.maxSize 16384 in
private noncomputable instance (t a : Nat) : Decidable (Allowed21 t a) := by
  unfold Allowed21
  infer_instance

private theorem late_0 : ∀ a b c d : Fin 2,
    (0+a.val)/10=0 →
    ((late23 0 a.val b.val).getD 6 0+c.val)/10=0 →
    (late25 0 a.val b.val c.val d.val).getD 5 0=9 →
    LateCases 0 a.val b.val c.val := by
  decide +kernel

private theorem late_1 : ∀ a b c d : Fin 2,
    (1+a.val)/10=0 →
    ((late23 1 a.val b.val).getD 6 0+c.val)/10=0 →
    (late25 1 a.val b.val c.val d.val).getD 5 0=9 →
    LateCases 1 a.val b.val c.val := by
  decide +kernel

private theorem late_2 : ∀ a b c d : Fin 2,
    (2+a.val)/10=0 →
    ((late23 2 a.val b.val).getD 6 0+c.val)/10=0 →
    (late25 2 a.val b.val c.val d.val).getD 5 0=9 →
    LateCases 2 a.val b.val c.val := by
  decide +kernel

private theorem late_3 : ∀ a b c d : Fin 2,
    (3+a.val)/10=0 →
    ((late23 3 a.val b.val).getD 6 0+c.val)/10=0 →
    (late25 3 a.val b.val c.val d.val).getD 5 0=9 →
    LateCases 3 a.val b.val c.val := by
  decide +kernel

private theorem late_4 : ∀ a b c d : Fin 2,
    (4+a.val)/10=0 →
    ((late23 4 a.val b.val).getD 6 0+c.val)/10=0 →
    (late25 4 a.val b.val c.val d.val).getD 5 0=9 →
    LateCases 4 a.val b.val c.val := by
  decide +kernel

private theorem late_5 : ∀ a b c d : Fin 2,
    (5+a.val)/10=0 →
    ((late23 5 a.val b.val).getD 6 0+c.val)/10=0 →
    (late25 5 a.val b.val c.val d.val).getD 5 0=9 →
    LateCases 5 a.val b.val c.val := by
  decide +kernel

private theorem late_6 : ∀ a b c d : Fin 2,
    (6+a.val)/10=0 →
    ((late23 6 a.val b.val).getD 6 0+c.val)/10=0 →
    (late25 6 a.val b.val c.val d.val).getD 5 0=9 →
    LateCases 6 a.val b.val c.val := by
  decide +kernel

private theorem late_7 : ∀ a b c d : Fin 2,
    (7+a.val)/10=0 →
    ((late23 7 a.val b.val).getD 6 0+c.val)/10=0 →
    (late25 7 a.val b.val c.val d.val).getD 5 0=9 →
    LateCases 7 a.val b.val c.val := by
  decide +kernel

private theorem late_8 : ∀ a b c d : Fin 2,
    (8+a.val)/10=0 →
    ((late23 8 a.val b.val).getD 6 0+c.val)/10=0 →
    (late25 8 a.val b.val c.val d.val).getD 5 0=9 →
    LateCases 8 a.val b.val c.val := by
  decide +kernel

private theorem late_9 : ∀ a b c d : Fin 2,
    (9+a.val)/10=0 →
    ((late23 9 a.val b.val).getD 6 0+c.val)/10=0 →
    (late25 9 a.val b.val c.val d.val).getD 5 0=9 →
    LateCases 9 a.val b.val c.val := by
  decide +kernel

theorem late_certificate (t : Fin 19) (a b c d : Fin 2)
    (gate21 : (t.val+a.val)/10=0)
    (gate23 : ((late23 t.val a.val b.val).getD 6 0+c.val)/10=0)
    (exit25 : (late25 t.val a.val b.val c.val d.val).getD 5 0=9) :
    LateCases t.val a.val b.val c.val := by
  have choices : t.val=0 ∨ t.val=1 ∨ t.val=2 ∨ t.val=3 ∨ t.val=4 ∨ t.val=5 ∨ t.val=6 ∨ t.val=7 ∨ t.val=8 ∨ t.val=9 := by omega
  rcases choices with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
  · simpa only [ht] using late_0 a b c d
      (by simpa only [ht] using gate21)
      (by simpa only [ht] using gate23)
      (by simpa only [ht] using exit25)
  · simpa only [ht] using late_1 a b c d
      (by simpa only [ht] using gate21)
      (by simpa only [ht] using gate23)
      (by simpa only [ht] using exit25)
  · simpa only [ht] using late_2 a b c d
      (by simpa only [ht] using gate21)
      (by simpa only [ht] using gate23)
      (by simpa only [ht] using exit25)
  · simpa only [ht] using late_3 a b c d
      (by simpa only [ht] using gate21)
      (by simpa only [ht] using gate23)
      (by simpa only [ht] using exit25)
  · simpa only [ht] using late_4 a b c d
      (by simpa only [ht] using gate21)
      (by simpa only [ht] using gate23)
      (by simpa only [ht] using exit25)
  · simpa only [ht] using late_5 a b c d
      (by simpa only [ht] using gate21)
      (by simpa only [ht] using gate23)
      (by simpa only [ht] using exit25)
  · simpa only [ht] using late_6 a b c d
      (by simpa only [ht] using gate21)
      (by simpa only [ht] using gate23)
      (by simpa only [ht] using exit25)
  · simpa only [ht] using late_7 a b c d
      (by simpa only [ht] using gate21)
      (by simpa only [ht] using gate23)
      (by simpa only [ht] using exit25)
  · simpa only [ht] using late_8 a b c d
      (by simpa only [ht] using gate21)
      (by simpa only [ht] using gate23)
      (by simpa only [ht] using exit25)
  · simpa only [ht] using late_9 a b c d
      (by simpa only [ht] using gate21)
      (by simpa only [ht] using gate23)
      (by simpa only [ht] using exit25)

theorem late_values (t a b c : Nat) (h : LateCases t a b c) : Allowed21 t a := by
  rcases h with h | h | h | h
  · exact Or.inl ⟨h.1,h.2.1⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h.1,h.2.1⟩))

def early18 (x a : Nat) : List Nat :=
  (step 17 [10,7,6,8,11,13,17,x] a).take 8
def early19 (x a b : Nat) : List Nat := (step 18 (early18 x a) b).take 8
def early20 (x a b c : Nat) : List Nat := (step 19 (early19 x a b) c).take 8
def early21 (x a b c d : Nat) : List Nat := (step 20 (early20 x a b c) d).take 7

def EarlyCases (x a b c d t e : Nat) : Prop :=
  (x=10 ∧ a=1 ∧ c=0 ∧ d=1 ∧ t=2 ∧ e=1) ∨
  (x=15 ∧ a=0 ∧ c=0 ∧ d=1 ∧ t=2 ∧ e=1) ∨
  (x=14 ∧ a=0 ∧ b=0 ∧ c=1 ∧ t=7 ∧ e=0)

def EighthCases (x a : Nat) : Prop :=
  (x=10 ∧ a=1) ∨ (x=14 ∧ a=0) ∨ (x=15 ∧ a=0)

set_option synthInstance.maxSize 16384 in
private noncomputable instance (x a b c d t e : Nat) :
    Decidable (EarlyCases x a b c d t e) := by
  unfold EarlyCases
  infer_instance

set_option synthInstance.maxSize 16384 in
private noncomputable instance (x a : Nat) : Decidable (EighthCases x a) := by
  unfold EighthCases
  infer_instance

private theorem early_9 : ∀ a b c d e : Fin 2,
    (9+a.val)/10=1 →
    ((early19 9 a.val b.val).getD 7 0+c.val)/10=0 →
    Allowed21 ((early21 9 a.val b.val c.val d.val).getD 6 0) e.val →
    EarlyCases 9 a.val b.val c.val d.val
      ((early21 9 a.val b.val c.val d.val).getD 6 0) e.val := by
  decide +kernel

private theorem early_10 : ∀ a b c d e : Fin 2,
    (10+a.val)/10=1 →
    ((early19 10 a.val b.val).getD 7 0+c.val)/10=0 →
    Allowed21 ((early21 10 a.val b.val c.val d.val).getD 6 0) e.val →
    EarlyCases 10 a.val b.val c.val d.val
      ((early21 10 a.val b.val c.val d.val).getD 6 0) e.val := by
  decide +kernel

private theorem early_11 : ∀ a b c d e : Fin 2,
    (11+a.val)/10=1 →
    ((early19 11 a.val b.val).getD 7 0+c.val)/10=0 →
    Allowed21 ((early21 11 a.val b.val c.val d.val).getD 6 0) e.val →
    EarlyCases 11 a.val b.val c.val d.val
      ((early21 11 a.val b.val c.val d.val).getD 6 0) e.val := by
  decide +kernel

private theorem early_12 : ∀ a b c d e : Fin 2,
    (12+a.val)/10=1 →
    ((early19 12 a.val b.val).getD 7 0+c.val)/10=0 →
    Allowed21 ((early21 12 a.val b.val c.val d.val).getD 6 0) e.val →
    EarlyCases 12 a.val b.val c.val d.val
      ((early21 12 a.val b.val c.val d.val).getD 6 0) e.val := by
  decide +kernel

private theorem early_13 : ∀ a b c d e : Fin 2,
    (13+a.val)/10=1 →
    ((early19 13 a.val b.val).getD 7 0+c.val)/10=0 →
    Allowed21 ((early21 13 a.val b.val c.val d.val).getD 6 0) e.val →
    EarlyCases 13 a.val b.val c.val d.val
      ((early21 13 a.val b.val c.val d.val).getD 6 0) e.val := by
  decide +kernel

private theorem early_14 : ∀ a b c d e : Fin 2,
    (14+a.val)/10=1 →
    ((early19 14 a.val b.val).getD 7 0+c.val)/10=0 →
    Allowed21 ((early21 14 a.val b.val c.val d.val).getD 6 0) e.val →
    EarlyCases 14 a.val b.val c.val d.val
      ((early21 14 a.val b.val c.val d.val).getD 6 0) e.val := by
  decide +kernel

private theorem early_15 : ∀ a b c d e : Fin 2,
    (15+a.val)/10=1 →
    ((early19 15 a.val b.val).getD 7 0+c.val)/10=0 →
    Allowed21 ((early21 15 a.val b.val c.val d.val).getD 6 0) e.val →
    EarlyCases 15 a.val b.val c.val d.val
      ((early21 15 a.val b.val c.val d.val).getD 6 0) e.val := by
  decide +kernel

private theorem early_16 : ∀ a b c d e : Fin 2,
    (16+a.val)/10=1 →
    ((early19 16 a.val b.val).getD 7 0+c.val)/10=0 →
    Allowed21 ((early21 16 a.val b.val c.val d.val).getD 6 0) e.val →
    EarlyCases 16 a.val b.val c.val d.val
      ((early21 16 a.val b.val c.val d.val).getD 6 0) e.val := by
  decide +kernel

theorem early_certificate (x : Fin 19) (a b c d e : Fin 2)
    (lower : 9≤x.val) (upper : x.val≤16)
    (gate17 : (x.val+a.val)/10=1)
    (gate19 : ((early19 x.val a.val b.val).getD 7 0+c.val)/10=0)
    (later : Allowed21 ((early21 x.val a.val b.val c.val d.val).getD 6 0) e.val) :
    EarlyCases x.val a.val b.val c.val d.val
      ((early21 x.val a.val b.val c.val d.val).getD 6 0) e.val := by
  have choices : x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 := by omega
  rcases choices with hx | hx | hx | hx | hx | hx | hx | hx
  · simpa only [hx] using early_9 a b c d e
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using later)
  · simpa only [hx] using early_10 a b c d e
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using later)
  · simpa only [hx] using early_11 a b c d e
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using later)
  · simpa only [hx] using early_12 a b c d e
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using later)
  · simpa only [hx] using early_13 a b c d e
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using later)
  · simpa only [hx] using early_14 a b c d e
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using later)
  · simpa only [hx] using early_15 a b c d e
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using later)
  · simpa only [hx] using early_16 a b c d e
      (by simpa only [hx] using gate17)
      (by simpa only [hx] using gate19)
      (by simpa only [hx] using later)

theorem early_values (x a b c d t e : Nat)
    (h : EarlyCases x a b c d t e) : EighthCases x a := by
  rcases h with h | h | h
  · exact Or.inl ⟨h.1,h.2.1⟩
  · exact Or.inr (Or.inr ⟨h.1,h.2.1⟩)
  · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)

def SourceCases (y a c x e : Nat) : Prop :=
  (y=10 ∧ a=1 ∧ c=0 ∧ x=10 ∧ e=1) ∨
  (y=12 ∧ a=1 ∧ c=1 ∧ x=10 ∧ e=1) ∨
  (y=11 ∧ a=1 ∧ c=0 ∧ x=14 ∧ e=0) ∨
  (y=13 ∧ a=1 ∧ c=1 ∧ x=14 ∧ e=0) ∨
  (y=11 ∧ a=1 ∧ c=1 ∧ x=15 ∧ e=0) ∨
  (y=14 ∧ a=0 ∧ c=0 ∧ x=15 ∧ e=0)

set_option synthInstance.maxSize 32768 in
private noncomputable instance (y a c x e : Nat) :
    Decidable (SourceCases y a c x e) := by
  unfold SourceCases
  infer_instance

private theorem source_10 : ∀ a b c d e : Fin 2,
    (10+a.val)/10=1 →
    ((Terminal13SevenTenThirteenSeventeen.row14 10 a.val).getD 8 0+b.val)/10=0 →
    ((Terminal13SevenTenThirteenSeventeen.row15 10 a.val b.val).getD 8 0+c.val)/10=1 →
    EighthCases ((Terminal13SevenTenThirteenSeventeen.row17 10 a.val b.val c.val d.val).getD 7 0) e.val →
    SourceCases 10 a.val c.val
      ((Terminal13SevenTenThirteenSeventeen.row17 10 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem source_11 : ∀ a b c d e : Fin 2,
    (11+a.val)/10=1 →
    ((Terminal13SevenTenThirteenSeventeen.row14 11 a.val).getD 8 0+b.val)/10=0 →
    ((Terminal13SevenTenThirteenSeventeen.row15 11 a.val b.val).getD 8 0+c.val)/10=1 →
    EighthCases ((Terminal13SevenTenThirteenSeventeen.row17 11 a.val b.val c.val d.val).getD 7 0) e.val →
    SourceCases 11 a.val c.val
      ((Terminal13SevenTenThirteenSeventeen.row17 11 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem source_12 : ∀ a b c d e : Fin 2,
    (12+a.val)/10=1 →
    ((Terminal13SevenTenThirteenSeventeen.row14 12 a.val).getD 8 0+b.val)/10=0 →
    ((Terminal13SevenTenThirteenSeventeen.row15 12 a.val b.val).getD 8 0+c.val)/10=1 →
    EighthCases ((Terminal13SevenTenThirteenSeventeen.row17 12 a.val b.val c.val d.val).getD 7 0) e.val →
    SourceCases 12 a.val c.val
      ((Terminal13SevenTenThirteenSeventeen.row17 12 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem source_13 : ∀ a b c d e : Fin 2,
    (13+a.val)/10=1 →
    ((Terminal13SevenTenThirteenSeventeen.row14 13 a.val).getD 8 0+b.val)/10=0 →
    ((Terminal13SevenTenThirteenSeventeen.row15 13 a.val b.val).getD 8 0+c.val)/10=1 →
    EighthCases ((Terminal13SevenTenThirteenSeventeen.row17 13 a.val b.val c.val d.val).getD 7 0) e.val →
    SourceCases 13 a.val c.val
      ((Terminal13SevenTenThirteenSeventeen.row17 13 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

private theorem source_14 : ∀ a b c d e : Fin 2,
    (14+a.val)/10=1 →
    ((Terminal13SevenTenThirteenSeventeen.row14 14 a.val).getD 8 0+b.val)/10=0 →
    ((Terminal13SevenTenThirteenSeventeen.row15 14 a.val b.val).getD 8 0+c.val)/10=1 →
    EighthCases ((Terminal13SevenTenThirteenSeventeen.row17 14 a.val b.val c.val d.val).getD 7 0) e.val →
    SourceCases 14 a.val c.val
      ((Terminal13SevenTenThirteenSeventeen.row17 14 a.val b.val c.val d.val).getD 7 0) e.val := by
  decide +kernel

theorem source_certificate (y : Fin 19) (a b c d e : Fin 2)
    (lower : 10≤y.val) (upper : y.val≤14)
    (gate13 : (y.val+a.val)/10=1)
    (gate14 : ((Terminal13SevenTenThirteenSeventeen.row14 y.val a.val).getD 8 0+b.val)/10=0)
    (gate15 : ((Terminal13SevenTenThirteenSeventeen.row15 y.val a.val b.val).getD 8 0+c.val)/10=1)
    (later : EighthCases ((Terminal13SevenTenThirteenSeventeen.row17 y.val a.val b.val c.val d.val).getD 7 0) e.val) :
    SourceCases y.val a.val c.val
      ((Terminal13SevenTenThirteenSeventeen.row17 y.val a.val b.val c.val d.val).getD 7 0) e.val := by
  have choices : y.val=10 ∨ y.val=11 ∨ y.val=12 ∨ y.val=13 ∨ y.val=14 := by omega
  rcases choices with hy | hy | hy | hy | hy
  · simpa only [hy] using source_10 a b c d e
      (by simpa only [hy] using gate13)
      (by simpa only [hy] using gate14)
      (by simpa only [hy] using gate15)
      (by simpa only [hy] using later)
  · simpa only [hy] using source_11 a b c d e
      (by simpa only [hy] using gate13)
      (by simpa only [hy] using gate14)
      (by simpa only [hy] using gate15)
      (by simpa only [hy] using later)
  · simpa only [hy] using source_12 a b c d e
      (by simpa only [hy] using gate13)
      (by simpa only [hy] using gate14)
      (by simpa only [hy] using gate15)
      (by simpa only [hy] using later)
  · simpa only [hy] using source_13 a b c d e
      (by simpa only [hy] using gate13)
      (by simpa only [hy] using gate14)
      (by simpa only [hy] using gate15)
      (by simpa only [hy] using later)
  · simpa only [hy] using source_14 a b c d e
      (by simpa only [hy] using gate13)
      (by simpa only [hy] using gate14)
      (by simpa only [hy] using gate15)
      (by simpa only [hy] using later)

theorem source_values (y a c x e : Nat) (h : SourceCases y a c x e) :
    (x=10 ∨ x=14 ∨ x=15) ∧ (x=10 → e=1) ∧ (x≠10 → e=0) := by
  rcases h with h | h | h | h | h | h <;> omega

#print axioms late_certificate
#print axioms late_values
#print axioms early_certificate
#print axioms early_values
#print axioms source_certificate
#print axioms source_values
end W20ScalarT240.Terminal13SevenTenThirteenNineHighEarly
