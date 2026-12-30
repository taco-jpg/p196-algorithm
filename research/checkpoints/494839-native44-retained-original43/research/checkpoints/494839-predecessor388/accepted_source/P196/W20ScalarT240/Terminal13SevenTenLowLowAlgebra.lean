import P196.W20ScalarT240.Terminal13SevenTenLowHighAlgebra

namespace W20ScalarT240.Terminal13SevenTenLowLow
open Terminal76Boundary
open Terminal13SevenTenLowHigh (u14 v15 w16 row14 row15 row16 row17)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def t17 (y a b c d : Nat) : Nat :=
  (w16 y a b c+1)%10+3+(w16 y a b c+d)/10

def EarlyRows (y a b c d : Nat) : Prop :=
  row14 y a=[17,12,12,16,15,0,u14 y a] ∧
  row15 y a b=[8,11,6,10,13,6,v15 y a b] ∧
  row16 y a b c=[17,2,14,1,7,13,w16 y a b c] ∧
  row17 y a b c d=[10,7,6,8,11,t17 y a b c d]

set_option synthInstance.maxSize 16384 in
private noncomputable instance (y a b c d : Nat) : Decidable (EarlyRows y a b c d) := by
  unfold EarlyRows
  infer_instance

private theorem early_finite : ∀ y : Fin 10, ∀ a b c d : Fin 2,
    5≤y.val → (y.val+a.val)/10=0 →
    ((row15 y.val a.val b.val).getD 6 0+c.val)/10=0 →
    EarlyRows y.val a.val b.val c.val d.val := by
  decide +kernel

theorem early_certificate (y : Fin 19) (a b c d : Fin 2)
    (hy : 5≤y.val) (gate13 : (y.val+a.val)/10=0)
    (gate15 : ((row15 y.val a.val b.val).getD 6 0+c.val)/10=0) :
    EarlyRows y.val a.val b.val c.val d.val := by
  have hy10 : y.val<10 := by omega
  exact early_finite ⟨y.val,hy10⟩ a b c d hy gate13 gate15

def SourceCases (y a b c t : Nat) : Prop :=
  (t=10 ∧ ((y=5 ∧ a=1 ∧ c=0) ∨ (y=7 ∧ a=1 ∧ c=1))) ∨
  (t=11 ∧ ((y=5 ∧ a=1 ∧ c=1) ∨ (y=8 ∧ a=0 ∧ c=0))) ∨
  (t=13 ∧ c=0 ∧ ((y=8 ∧ a=1) ∨ (y=9 ∧ a=0 ∧ b=0)))

set_option synthInstance.maxSize 16384 in
private noncomputable instance (y a b c t : Nat) : Decidable (SourceCases y a b c t) := by
  unfold SourceCases
  infer_instance

set_option synthInstance.maxSize 16384 in
private theorem source_at_5 : ∀ a b c d e : Fin 2,
    (5+a.val)/10=0 → (v15 5 a.val b.val+c.val)/10=0 →
    (t17 5 a.val b.val c.val d.val+e.val)/10=1 →
    t17 5 a.val b.val c.val d.val≠9 →
    t17 5 a.val b.val c.val d.val≠12 →
    SourceCases 5 a.val b.val c.val (t17 5 a.val b.val c.val d.val) := by
  unfold SourceCases
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem source_at_6 : ∀ a b c d e : Fin 2,
    (6+a.val)/10=0 → (v15 6 a.val b.val+c.val)/10=0 →
    (t17 6 a.val b.val c.val d.val+e.val)/10=1 →
    t17 6 a.val b.val c.val d.val≠9 →
    t17 6 a.val b.val c.val d.val≠12 →
    SourceCases 6 a.val b.val c.val (t17 6 a.val b.val c.val d.val) := by
  unfold SourceCases
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem source_at_7 : ∀ a b c d e : Fin 2,
    (7+a.val)/10=0 → (v15 7 a.val b.val+c.val)/10=0 →
    (t17 7 a.val b.val c.val d.val+e.val)/10=1 →
    t17 7 a.val b.val c.val d.val≠9 →
    t17 7 a.val b.val c.val d.val≠12 →
    SourceCases 7 a.val b.val c.val (t17 7 a.val b.val c.val d.val) := by
  unfold SourceCases
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem source_at_8 : ∀ a b c d e : Fin 2,
    (8+a.val)/10=0 → (v15 8 a.val b.val+c.val)/10=0 →
    (t17 8 a.val b.val c.val d.val+e.val)/10=1 →
    t17 8 a.val b.val c.val d.val≠9 →
    t17 8 a.val b.val c.val d.val≠12 →
    SourceCases 8 a.val b.val c.val (t17 8 a.val b.val c.val d.val) := by
  unfold SourceCases
  decide +kernel

set_option synthInstance.maxSize 16384 in
private theorem source_at_9 : ∀ a b c d e : Fin 2,
    (9+a.val)/10=0 → (v15 9 a.val b.val+c.val)/10=0 →
    (t17 9 a.val b.val c.val d.val+e.val)/10=1 →
    t17 9 a.val b.val c.val d.val≠9 →
    t17 9 a.val b.val c.val d.val≠12 →
    SourceCases 9 a.val b.val c.val (t17 9 a.val b.val c.val d.val) := by
  unfold SourceCases
  decide +kernel

private theorem source_finite : ∀ y : Fin 10, ∀ a b c d e : Fin 2,
    5≤y.val → (y.val+a.val)/10=0 → (v15 y.val a.val b.val+c.val)/10=0 →
    (t17 y.val a.val b.val c.val d.val+e.val)/10=1 →
    t17 y.val a.val b.val c.val d.val≠9 →
    t17 y.val a.val b.val c.val d.val≠12 →
    SourceCases y.val a.val b.val c.val (t17 y.val a.val b.val c.val d.val) := by
  intro y a b c d e hy gate13 gate15 gate17 no_nine no_twelve
  rcases y with ⟨y,hy10⟩
  change 5≤y at hy
  have ys : y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 := by omega
  rcases ys with rfl | rfl | rfl | rfl | rfl
  · exact source_at_5 a b c d e gate13 gate15 gate17 no_nine no_twelve
  · exact source_at_6 a b c d e gate13 gate15 gate17 no_nine no_twelve
  · exact source_at_7 a b c d e gate13 gate15 gate17 no_nine no_twelve
  · exact source_at_8 a b c d e gate13 gate15 gate17 no_nine no_twelve
  · exact source_at_9 a b c d e gate13 gate15 gate17 no_nine no_twelve

theorem source_certificate (y : Fin 19) (a b c d e : Fin 2)
    (hy : 5≤y.val) (gate13 : (y.val+a.val)/10=0)
    (gate15 : (v15 y.val a.val b.val+c.val)/10=0)
    (gate17 : (t17 y.val a.val b.val c.val d.val+e.val)/10=1)
    (no_nine : t17 y.val a.val b.val c.val d.val≠9)
    (no_twelve : t17 y.val a.val b.val c.val d.val≠12) :
    SourceCases y.val a.val b.val c.val (t17 y.val a.val b.val c.val d.val) := by
  have hy10 : y.val<10 := by omega
  exact source_finite ⟨y.val,hy10⟩ a b c d e hy gate13 gate15 gate17 no_nine no_twelve

theorem source_values (y a b c t : Nat) (p : SourceCases y a b c t) :
    t=10 ∨ t=11 ∨ t=13 := by
  rcases p with p | p | p
  · exact Or.inl p.1
  · exact Or.inr (Or.inl p.1)
  · exact Or.inr (Or.inr p.1)

theorem thirteen_source (y a b c t : Nat) (p : SourceCases y a b c t)
    (safe : ¬(y=9 ∧ a=0 ∧ b=0 ∧ c=0)) (ht : t=13) :
    y=8 ∧ a=1 ∧ c=0 := by
  unfold SourceCases at p
  omega

theorem seventh_reduced_ports (a b c d : Nat) (q22 q23 q24 q25 : List Nat)
    (p : Terminal21ThirteenLowFourth.ReducedProfile 7 a b c d q22 q23 q24 q25) :
    a=0 ∧ c=1 ∧ q25=[8,12,14] := by
  rcases p.2.2.2 with h | h | h
  · rcases h.1 with h' | h' <;> omega
  · rcases h.1 with h' | h'
    · omega
    · exact ⟨h'.2.1,h.2.1,h.2.2.2.2⟩
  · rcases h.1 with h' | h' | h' <;> omega

def late18 (e : Nat) : List Nat := (step 17 [10,7,6,8,11,13] e).take 6
def late19 (e f : Nat) : List Nat := (step 18 (late18 e) f).take 6
def late20 (e f g : Nat) : List Nat := (step 19 (late19 e f) g).take 6
def late21 (e f g h : Nat) : List Nat := (step 20 (late20 e f g) h).take 5

def ThirteenRows (e f g h : Nat) : Prop :=
  late18 e=[1,15,12,17,3,7+e] ∧
  late19 e f=[6,7,9,11,11,10+e] ∧
  late20 e f g=[12,15,9,3,4,1+2*e+g] ∧
  late21 e f g h=[9,5,13,7,5+2*e+g]

private noncomputable instance (e f g h : Nat) : Decidable (ThirteenRows e f g h) := by
  unfold ThirteenRows
  infer_instance

theorem thirteen_trace : ∀ e f g h : Fin 2, ThirteenRows e.val f.val g.val h.val := by
  decide +kernel

theorem thirteen_select (e g i j k l : Nat) (he : e≤1) (hg : g≤1)
    (p : Terminal17FifteenFuture.TailSelected 1 (5+2*e+g) i j k l)
    (safe : 5+2*e+g=8 → i=0) :
    e=1 ∧ i+g=1 ∧ k=1 := by
  unfold Terminal17FifteenFuture.TailSelected at p
  omega

private theorem tail_seven : ∀ j l : Fin 2,
    Terminal17FifteenFuture.tail22 1 7 1=[18,11,6,15,15] ∧
    Terminal17FifteenFuture.tail23 1 7 1 j=[16,11,8,12,12] ∧
    Terminal17FifteenFuture.tail24 1 7 1 j 1=[14,3,18,5,6] ∧
    Terminal17FifteenFuture.tail25 1 7 1 j 1 l=[8,12,14,11] := by
  decide +kernel

private theorem tail_eight : ∀ j l : Fin 2,
    Terminal17FifteenFuture.tail22 1 8 0=[18,11,6,15,16] ∧
    Terminal17FifteenFuture.tail23 1 8 0 j=[16,11,8,12,13] ∧
    Terminal17FifteenFuture.tail24 1 8 0 j 1=[14,3,18,5,8] ∧
    Terminal17FifteenFuture.tail25 1 8 0 j 1 l=[8,12,14,13] := by
  decide +kernel

theorem thirteen_tail (e g i j k l : Fin 2) (t : Fin 19)
    (eone : e.val=1) (sum : i.val+g.val=1) (kval : k.val=1)
    (tval : t.val=5+2*e.val+g.val) :
    Terminal17FifteenFuture.tail22 1 t i=[18,11,6,15,15+g.val] ∧
    Terminal17FifteenFuture.tail23 1 t i j=[16,11,8,12,12+g.val] ∧
    Terminal17FifteenFuture.tail24 1 t i j k=[14,3,18,5,6+2*g.val] ∧
    Terminal17FifteenFuture.tail25 1 t i j k l=[8,12,14,11+2*g.val] := by
  have gb : g.val=0 ∨ g.val=1 := by have := g.isLt; omega
  have ksame : k=1 := Fin.ext kval
  subst k
  rcases gb with hg | hg
  · have ti : t=7 := Fin.ext (by omega)
    have ii : i=1 := Fin.ext (by omega)
    subst t
    subst i
    simpa only [hg] using tail_seven j l
  · have ti : t=8 := Fin.ext (by omega)
    have ii : i=0 := Fin.ext (by omega)
    subst t
    subst i
    simpa only [hg] using tail_eight j l

theorem withdrawn_offset_counterexample :
    late21 0 0 0 0=[9,5,13,7,5] ∧
    late21 0 0 0 0≠[9,5,13,7,6] := by
  decide +kernel

#print axioms early_certificate
#print axioms source_certificate
#print axioms source_values
#print axioms thirteen_source
#print axioms seventh_reduced_ports
#print axioms thirteen_trace
#print axioms thirteen_select
#print axioms thirteen_tail
#print axioms withdrawn_offset_counterexample
end W20ScalarT240.Terminal13SevenTenLowLow
