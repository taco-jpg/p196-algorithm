import P196.Actual196NongrowthAdjacency.OuterElevenTenNinthCarryBoundary

/-!
SOURCE_ONLY_UNCOMPILED. Correlated eighth-column support on the SAME
actual196 U4=9, U5=9 branch. Both incoming edges use the actual canonical
rows at t-2 and t-1. The six future edges use the SAME target row and
the original seven-step palindrome. No new public age or width premise.
The closed certificates prove Boolean equalities by kernel reduction;
their separate soundness lemmas retain all physical guards.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineEighthJoint

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private structure Eight where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat

private theorem eight_ext (p q : Eight)
    (h0 : p.c0 = q.c0)
    (h1 : p.c1 = q.c1)
    (h2 : p.c2 = q.c2)
    (h3 : p.c3 = q.c3)
    (h4 : p.c4 = q.c4)
    (h5 : p.c5 = q.c5)
    (h6 : p.c6 = q.c6)
    (h7 : p.c7 = q.c7) : p = q := by
  cases p
  cases q
  cases h0
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  cases h6
  cases h7
  rfl

private def readEight (q : Nat → Nat) : Eight :=
  ⟨q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7⟩

private def seedEight (x z : Nat) : Eight := ⟨1, 7, 15, 10, 9, 9, x, z⟩

private def lowEight (p : Eight) : Eight :=
  let l0 := 0
  let l1 := (p.c0 + l0) / 10
  let l2 := (p.c1 + l1) / 10
  let l3 := (p.c2 + l2) / 10
  let l4 := (p.c3 + l3) / 10
  let l5 := (p.c4 + l4) / 10
  let l6 := (p.c5 + l5) / 10
  let l7 := (p.c6 + l6) / 10
  ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩

private def highEight (p : Eight) (a : Nat) : Eight :=
  let h7 := (p.c7 + a) / 10
  let h6 := (p.c6 + h7) / 10
  let h5 := (p.c5 + h6) / 10
  let h4 := (p.c4 + h5) / 10
  let h3 := (p.c3 + h4) / 10
  let h2 := (p.c2 + h3) / 10
  let h1 := (p.c1 + h2) / 10
  let h0 := (p.c0 + h1) / 10
  ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private def ngEight (p : Eight) (a : Nat) : Eight :=
  let l := lowEight p
  let h := highEight p a
  ⟨(p.c0 + l.c0) % 10 + (p.c0 + h.c1) % 10, (p.c1 + l.c1) % 10 + (p.c1 + h.c2) % 10, (p.c2 + l.c2) % 10 + (p.c2 + h.c3) % 10, (p.c3 + l.c3) % 10 + (p.c3 + h.c4) % 10, (p.c4 + l.c4) % 10 + (p.c4 + h.c5) % 10, (p.c5 + l.c5) % 10 + (p.c5 + h.c6) % 10, (p.c6 + l.c6) % 10 + (p.c6 + h.c7) % 10, (p.c7 + l.c7) % 10 + (p.c7 + a) % 10⟩

private def gEight (p : Eight) (a : Nat) : Eight :=
  let l := lowEight p
  let h := highEight p a
  ⟨(p.c0 + l.c0) % 10 + 1, (p.c1 + l.c1) % 10 + (p.c0 + h.c1) % 10, (p.c2 + l.c2) % 10 + (p.c1 + h.c2) % 10, (p.c3 + l.c3) % 10 + (p.c2 + h.c3) % 10, (p.c4 + l.c4) % 10 + (p.c3 + h.c4) % 10, (p.c5 + l.c5) % 10 + (p.c4 + h.c5) % 10, (p.c6 + l.c6) % 10 + (p.c5 + h.c6) % 10, (p.c7 + l.c7) % 10 + (p.c6 + h.c7) % 10⟩

private abbrev SmallEight (p : Eight) : Prop :=
  p.c0 ≤ 9 ∧ p.c1 ≤ 9 ∧ p.c2 ≤ 9 ∧ p.c3 ≤ 9 ∧ p.c4 ≤ 9 ∧ p.c5 ≤ 9 ∧ p.c6 ≤ 9 ∧ p.c7 ≤ 9

private def grandSeed (a5 x y : Nat) : Eight :=
  ⟨9, 16, 11, 9, 7, a5, x, y⟩

private abbrev IncomingSupport (x z : Nat) : Prop :=
  (x = 0 → z = 9 ∨ 15 ≤ z) ∧
  (x = 1 → z ≤ 7) ∧
  (x = 4 → 2 ≤ z ∧ z ≤ 13) ∧
  (x = 6 → z ≤ 15) ∧
  (x = 8 → 8 ≤ z ∧ z ≤ 17) ∧
  (x = 9 → 9 ≤ z)

private abbrev JointSupport (x z : Nat) : Prop :=
  (x = 0 ∧ z = 9) ∨
  (x = 0 ∧ z = 15) ∨
  (x = 0 ∧ z = 16) ∨
  (x = 0 ∧ z = 17) ∨
  (x = 0 ∧ z = 18) ∨
  (x = 1 ∧ z = 5) ∨
  (x = 1 ∧ z = 6) ∨
  (x = 4 ∧ z = 4) ∨
  (x = 4 ∧ z = 7) ∨
  (x = 4 ∧ z = 8) ∨
  (x = 4 ∧ z = 9) ∨
  (x = 8 ∧ z = 8) ∨
  (x = 8 ∧ z = 9) ∨
  (x = 8 ∧ z = 14) ∨
  (x = 8 ∧ z = 15) ∨
  (x = 8 ∧ z = 16) ∨
  (x = 8 ∧ z = 17) ∨
  (x = 9 ∧ z = 9)

private def smallEightTest (p : Eight) : Bool :=
  decide (p.c0 ≤ 9) && decide (p.c1 ≤ 9) && decide (p.c2 ≤ 9) && decide (p.c3 ≤ 9) && decide (p.c4 ≤ 9) && decide (p.c5 ≤ 9) && decide (p.c6 ≤ 9) && decide (p.c7 ≤ 9)

private def incomingTest (x z : Nat) : Bool :=
  (!decide (x = 0) || (decide (z = 9) || decide (15 ≤ z))) &&
  (!decide (x = 1) || decide (z ≤ 7)) &&
  (!decide (x = 4) || (decide (2 ≤ z) && decide (z ≤ 13))) &&
  (!decide (x = 6) || decide (z ≤ 15)) &&
  (!decide (x = 8) || (decide (8 ≤ z) && decide (z ≤ 17))) &&
  (!decide (x = 9) || decide (9 ≤ z))

private def jointTest (x z : Nat) : Bool :=
  (decide (x = 0) && decide (z = 9)) ||
  (decide (x = 0) && decide (z = 15)) ||
  (decide (x = 0) && decide (z = 16)) ||
  (decide (x = 0) && decide (z = 17)) ||
  (decide (x = 0) && decide (z = 18)) ||
  (decide (x = 1) && decide (z = 5)) ||
  (decide (x = 1) && decide (z = 6)) ||
  (decide (x = 4) && decide (z = 4)) ||
  (decide (x = 4) && decide (z = 7)) ||
  (decide (x = 4) && decide (z = 8)) ||
  (decide (x = 4) && decide (z = 9)) ||
  (decide (x = 8) && decide (z = 8)) ||
  (decide (x = 8) && decide (z = 9)) ||
  (decide (x = 8) && decide (z = 14)) ||
  (decide (x = 8) && decide (z = 15)) ||
  (decide (x = 8) && decide (z = 16)) ||
  (decide (x = 8) && decide (z = 17)) ||
  (decide (x = 9) && decide (z = 9))

private theorem smallEightTest_iff (p : Eight) :
    smallEightTest p = true ↔ SmallEight p := by
  simp only [smallEightTest, SmallEight, Bool.and_eq_true, decide_eq_true_eq]

private theorem incomingTest_iff (x z : Nat) :
    incomingTest x z = true ↔ IncomingSupport x z := by
  simp only [incomingTest, IncomingSupport, Bool.and_eq_true, Bool.or_eq_true,
    not_decide_eq_true, decide_eq_true_eq, Decidable.imp_iff_not_or]

private theorem jointTest_iff (x z : Nat) :
    jointTest x z = true ↔ JointSupport x z := by
  simp only [jointTest, JointSupport, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]

private def incomingCheck (p : Eight) : Bool :=
  !decide (p.c5 = 9) || (!decide (p.c6 ≤ 9) || incomingTest p.c6 p.c7)

private theorem incomingCheck_sound (p : Eight)
    (h : incomingCheck p = true) (h5 : p.c5 = 9) (h6 : p.c6 ≤ 9) :
    IncomingSupport p.c6 p.c7 := by
  have hb5 : decide (p.c5 = 9) = true := decide_eq_true h5
  have hb6 : decide (p.c6 ≤ 9) = true := decide_eq_true h6
  apply (incomingTest_iff p.c6 p.c7).mp
  simpa only [incomingCheck, hb5, hb6, Bool.not_true, Bool.false_or] using h

private def futureCheck (x z : Nat) (p : Eight) : Bool :=
  !incomingTest x z || (!smallEightTest p || jointTest x z)

private theorem futureCheck_sound (x z : Nat) (p : Eight)
    (h : futureCheck x z p = true)
    (hi : IncomingSupport x z) (hs : SmallEight p) :
    JointSupport x z := by
  have hbi : incomingTest x z = true := (incomingTest_iff x z).mpr hi
  have hbs : smallEightTest p = true := (smallEightTest_iff p).mpr hs
  apply (jointTest_iff x z).mp
  simpa only [futureCheck, hbi, hbs, Bool.not_true, Bool.false_or] using h

private def incomingModel (a5 x y a b : Nat) : Eight :=
  gEight (gEight (grandSeed a5 x y) a) b

private def futureModel (x z a b c d e f : Nat) : Eight :=
  let q := ngEight (ngEight (ngEight (seedEight x z) a) b) c
  ngEight (ngEight (gEight q d) e) f

private theorem incoming_row_3_0 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 0 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_1 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 1 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_2 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 2 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_3 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 3 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_4 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 4 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_5 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 5 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_6 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 6 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_7 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 7 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_8 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 8 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_9 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 9 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_10 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 10 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_11 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 11 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_12 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 12 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_13 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 13 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_14 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 14 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_15 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 15 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_16 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 16 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_17 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 17 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_3_18 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 18 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_incoming_three :
    ∀ (x y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 3 x.val y.val a.val b.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 0) y.val a.val b.val) = true)
    incoming_row_3_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 1) y.val a.val b.val) = true)
    incoming_row_3_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 2) y.val a.val b.val) = true)
    incoming_row_3_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 3) y.val a.val b.val) = true)
    incoming_row_3_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 4) y.val a.val b.val) = true)
    incoming_row_3_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 5) y.val a.val b.val) = true)
    incoming_row_3_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 6) y.val a.val b.val) = true)
    incoming_row_3_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 7) y.val a.val b.val) = true)
    incoming_row_3_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 8) y.val a.val b.val) = true)
    incoming_row_3_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 9) y.val a.val b.val) = true)
    incoming_row_3_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 10) y.val a.val b.val) = true)
    incoming_row_3_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 11) y.val a.val b.val) = true)
    incoming_row_3_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 12) y.val a.val b.val) = true)
    incoming_row_3_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 13) y.val a.val b.val) = true)
    incoming_row_3_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 14) y.val a.val b.val) = true)
    incoming_row_3_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 15) y.val a.val b.val) = true)
    incoming_row_3_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 16) y.val a.val b.val) = true)
    incoming_row_3_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 17) y.val a.val b.val) = true)
    incoming_row_3_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 3 (i.val + 18) y.val a.val b.val) = true)
    incoming_row_3_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem incoming_row_12_0 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 0 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_1 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 1 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_2 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 2 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_3 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 3 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_4 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 4 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_5 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 5 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_6 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 6 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_7 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 7 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_8 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 8 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_9 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 9 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_10 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 10 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_11 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 11 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_12 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 12 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_13 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 13 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_14 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 14 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_15 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 15 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_16 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 16 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_17 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 17 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_12_18 :
    ∀ (y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 18 y.val a.val b.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_incoming_twelve :
    ∀ (x y : Fin 19) (a b : Fin 2),
      incomingCheck (incomingModel 12 x.val y.val a.val b.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 0) y.val a.val b.val) = true)
    incoming_row_12_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 1) y.val a.val b.val) = true)
    incoming_row_12_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 2) y.val a.val b.val) = true)
    incoming_row_12_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 3) y.val a.val b.val) = true)
    incoming_row_12_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 4) y.val a.val b.val) = true)
    incoming_row_12_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 5) y.val a.val b.val) = true)
    incoming_row_12_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 6) y.val a.val b.val) = true)
    incoming_row_12_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 7) y.val a.val b.val) = true)
    incoming_row_12_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 8) y.val a.val b.val) = true)
    incoming_row_12_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 9) y.val a.val b.val) = true)
    incoming_row_12_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 10) y.val a.val b.val) = true)
    incoming_row_12_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 11) y.val a.val b.val) = true)
    incoming_row_12_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 12) y.val a.val b.val) = true)
    incoming_row_12_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 13) y.val a.val b.val) = true)
    incoming_row_12_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 14) y.val a.val b.val) = true)
    incoming_row_12_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 15) y.val a.val b.val) = true)
    incoming_row_12_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 16) y.val a.val b.val) = true)
    incoming_row_12_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 17) y.val a.val b.val) = true)
    incoming_row_12_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (y : Fin 19) (a b : Fin 2), incomingCheck (incomingModel 12 (i.val + 18) y.val a.val b.val) = true)
    incoming_row_12_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem future_row_0_0 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 0 (futureModel 0 0 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_1 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 1 (futureModel 0 1 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_2 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 2 (futureModel 0 2 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_3 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 3 (futureModel 0 3 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_4 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 4 (futureModel 0 4 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_5 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 5 (futureModel 0 5 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_6 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 6 (futureModel 0 6 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_7 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 7 (futureModel 0 7 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_8 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 8 (futureModel 0 8 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_9 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 9 (futureModel 0 9 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_10 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 10 (futureModel 0 10 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_11 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 11 (futureModel 0 11 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_12 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 12 (futureModel 0 12 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_13 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 13 (futureModel 0 13 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_14 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 14 (futureModel 0 14 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_15 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 15 (futureModel 0 15 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_16 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 16 (futureModel 0 16 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_17 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 17 (futureModel 0 17 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_0_18 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 0 18 (futureModel 0 18 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_column_0 :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      futureCheck 0 z.val (futureModel 0 z.val a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 0) (futureModel 0 (i.val + 0) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 1) (futureModel 0 (i.val + 1) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 2) (futureModel 0 (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 3) (futureModel 0 (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 4) (futureModel 0 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 5) (futureModel 0 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 6) (futureModel 0 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 7) (futureModel 0 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 8) (futureModel 0 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 9) (futureModel 0 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 10) (futureModel 0 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 11) (futureModel 0 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 12) (futureModel 0 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 13) (futureModel 0 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 14) (futureModel 0 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 15) (futureModel 0 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 16) (futureModel 0 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 17) (futureModel 0 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2), futureCheck 0 (i.val + 18) (futureModel 0 (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    future_row_0_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem future_row_1_0 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 0 (futureModel 1 0 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_1 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 1 (futureModel 1 1 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_2 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 2 (futureModel 1 2 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_3 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 3 (futureModel 1 3 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_4 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 4 (futureModel 1 4 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_5 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 5 (futureModel 1 5 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_6 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 6 (futureModel 1 6 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_7 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 7 (futureModel 1 7 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_8 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 8 (futureModel 1 8 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_9 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 9 (futureModel 1 9 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_10 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 10 (futureModel 1 10 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_11 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 11 (futureModel 1 11 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_12 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 12 (futureModel 1 12 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_13 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 13 (futureModel 1 13 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_14 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 14 (futureModel 1 14 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_15 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 15 (futureModel 1 15 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_16 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 16 (futureModel 1 16 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_17 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 17 (futureModel 1 17 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_1_18 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 1 18 (futureModel 1 18 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_column_1 :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      futureCheck 1 z.val (futureModel 1 z.val a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 0) (futureModel 1 (i.val + 0) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 1) (futureModel 1 (i.val + 1) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 2) (futureModel 1 (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 3) (futureModel 1 (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 4) (futureModel 1 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 5) (futureModel 1 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 6) (futureModel 1 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 7) (futureModel 1 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 8) (futureModel 1 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 9) (futureModel 1 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 10) (futureModel 1 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 11) (futureModel 1 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 12) (futureModel 1 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 13) (futureModel 1 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 14) (futureModel 1 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 15) (futureModel 1 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 16) (futureModel 1 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 17) (futureModel 1 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2), futureCheck 1 (i.val + 18) (futureModel 1 (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    future_row_1_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem future_row_2_0 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 0 (futureModel 2 0 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_1 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 1 (futureModel 2 1 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_2 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 2 (futureModel 2 2 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_3 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 3 (futureModel 2 3 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_4 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 4 (futureModel 2 4 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_5 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 5 (futureModel 2 5 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_6 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 6 (futureModel 2 6 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_7 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 7 (futureModel 2 7 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_8 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 8 (futureModel 2 8 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_9 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 9 (futureModel 2 9 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_10 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 10 (futureModel 2 10 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_11 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 11 (futureModel 2 11 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_12 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 12 (futureModel 2 12 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_13 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 13 (futureModel 2 13 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_14 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 14 (futureModel 2 14 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_15 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 15 (futureModel 2 15 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_16 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 16 (futureModel 2 16 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_17 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 17 (futureModel 2 17 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_2_18 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 2 18 (futureModel 2 18 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_column_2 :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      futureCheck 2 z.val (futureModel 2 z.val a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 0) (futureModel 2 (i.val + 0) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 1) (futureModel 2 (i.val + 1) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 2) (futureModel 2 (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 3) (futureModel 2 (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 4) (futureModel 2 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 5) (futureModel 2 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 6) (futureModel 2 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 7) (futureModel 2 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 8) (futureModel 2 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 9) (futureModel 2 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 10) (futureModel 2 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 11) (futureModel 2 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 12) (futureModel 2 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 13) (futureModel 2 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 14) (futureModel 2 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 15) (futureModel 2 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 16) (futureModel 2 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 17) (futureModel 2 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2), futureCheck 2 (i.val + 18) (futureModel 2 (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    future_row_2_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem future_row_3_0 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 0 (futureModel 3 0 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_1 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 1 (futureModel 3 1 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_2 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 2 (futureModel 3 2 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_3 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 3 (futureModel 3 3 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_4 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 4 (futureModel 3 4 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_5 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 5 (futureModel 3 5 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_6 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 6 (futureModel 3 6 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_7 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 7 (futureModel 3 7 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_8 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 8 (futureModel 3 8 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_9 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 9 (futureModel 3 9 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_10 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 10 (futureModel 3 10 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_11 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 11 (futureModel 3 11 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_12 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 12 (futureModel 3 12 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_13 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 13 (futureModel 3 13 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_14 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 14 (futureModel 3 14 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_15 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 15 (futureModel 3 15 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_16 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 16 (futureModel 3 16 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_17 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 17 (futureModel 3 17 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_3_18 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 3 18 (futureModel 3 18 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_column_3 :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      futureCheck 3 z.val (futureModel 3 z.val a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 0) (futureModel 3 (i.val + 0) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 1) (futureModel 3 (i.val + 1) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 2) (futureModel 3 (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 3) (futureModel 3 (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 4) (futureModel 3 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 5) (futureModel 3 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 6) (futureModel 3 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 7) (futureModel 3 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 8) (futureModel 3 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 9) (futureModel 3 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 10) (futureModel 3 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 11) (futureModel 3 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 12) (futureModel 3 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 13) (futureModel 3 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 14) (futureModel 3 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 15) (futureModel 3 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 16) (futureModel 3 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 17) (futureModel 3 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2), futureCheck 3 (i.val + 18) (futureModel 3 (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    future_row_3_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem future_row_4_0 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 0 (futureModel 4 0 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_1 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 1 (futureModel 4 1 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_2 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 2 (futureModel 4 2 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_3 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 3 (futureModel 4 3 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_4 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 4 (futureModel 4 4 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_5 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 5 (futureModel 4 5 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_6 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 6 (futureModel 4 6 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_7 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 7 (futureModel 4 7 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_8 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 8 (futureModel 4 8 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_9 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 9 (futureModel 4 9 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_10 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 10 (futureModel 4 10 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_11 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 11 (futureModel 4 11 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_12 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 12 (futureModel 4 12 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_13 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 13 (futureModel 4 13 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_14 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 14 (futureModel 4 14 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_15 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 15 (futureModel 4 15 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_16 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 16 (futureModel 4 16 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_17 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 17 (futureModel 4 17 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_4_18 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 4 18 (futureModel 4 18 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_column_4 :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      futureCheck 4 z.val (futureModel 4 z.val a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 0) (futureModel 4 (i.val + 0) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 1) (futureModel 4 (i.val + 1) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 2) (futureModel 4 (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 3) (futureModel 4 (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 4) (futureModel 4 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 5) (futureModel 4 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 6) (futureModel 4 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 7) (futureModel 4 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 8) (futureModel 4 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 9) (futureModel 4 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 10) (futureModel 4 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 11) (futureModel 4 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 12) (futureModel 4 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 13) (futureModel 4 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 14) (futureModel 4 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 15) (futureModel 4 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 16) (futureModel 4 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 17) (futureModel 4 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2), futureCheck 4 (i.val + 18) (futureModel 4 (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    future_row_4_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem future_row_5_0 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 0 (futureModel 5 0 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_1 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 1 (futureModel 5 1 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_2 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 2 (futureModel 5 2 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_3 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 3 (futureModel 5 3 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_4 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 4 (futureModel 5 4 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_5 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 5 (futureModel 5 5 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_6 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 6 (futureModel 5 6 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_7 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 7 (futureModel 5 7 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_8 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 8 (futureModel 5 8 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_9 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 9 (futureModel 5 9 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_10 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 10 (futureModel 5 10 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_11 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 11 (futureModel 5 11 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_12 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 12 (futureModel 5 12 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_13 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 13 (futureModel 5 13 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_14 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 14 (futureModel 5 14 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_15 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 15 (futureModel 5 15 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_16 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 16 (futureModel 5 16 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_17 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 17 (futureModel 5 17 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_5_18 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 5 18 (futureModel 5 18 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_column_5 :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      futureCheck 5 z.val (futureModel 5 z.val a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 0) (futureModel 5 (i.val + 0) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 1) (futureModel 5 (i.val + 1) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 2) (futureModel 5 (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 3) (futureModel 5 (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 4) (futureModel 5 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 5) (futureModel 5 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 6) (futureModel 5 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 7) (futureModel 5 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 8) (futureModel 5 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 9) (futureModel 5 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 10) (futureModel 5 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 11) (futureModel 5 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 12) (futureModel 5 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 13) (futureModel 5 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 14) (futureModel 5 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 15) (futureModel 5 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 16) (futureModel 5 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 17) (futureModel 5 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2), futureCheck 5 (i.val + 18) (futureModel 5 (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    future_row_5_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem future_row_6_0 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 0 (futureModel 6 0 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_1 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 1 (futureModel 6 1 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_2 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 2 (futureModel 6 2 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_3 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 3 (futureModel 6 3 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_4 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 4 (futureModel 6 4 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_5 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 5 (futureModel 6 5 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_6 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 6 (futureModel 6 6 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 (futureModel 6 7 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_8 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 8 (futureModel 6 8 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_9 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 9 (futureModel 6 9 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_10 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 10 (futureModel 6 10 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_11 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 11 (futureModel 6 11 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_12 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 12 (futureModel 6 12 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_13 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 13 (futureModel 6 13 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_14 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 14 (futureModel 6 14 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_15 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 15 (futureModel 6 15 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_16 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 16 (futureModel 6 16 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_17 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 17 (futureModel 6 17 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_18 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 18 (futureModel 6 18 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_column_6 :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      futureCheck 6 z.val (futureModel 6 z.val a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 0) (futureModel 6 (i.val + 0) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 1) (futureModel 6 (i.val + 1) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 2) (futureModel 6 (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 3) (futureModel 6 (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 4) (futureModel 6 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 5) (futureModel 6 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 6) (futureModel 6 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 7) (futureModel 6 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 8) (futureModel 6 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 9) (futureModel 6 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 10) (futureModel 6 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 11) (futureModel 6 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 12) (futureModel 6 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 13) (futureModel 6 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 14) (futureModel 6 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 15) (futureModel 6 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 16) (futureModel 6 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 17) (futureModel 6 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2), futureCheck 6 (i.val + 18) (futureModel 6 (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem future_row_7_0 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 0 (futureModel 7 0 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_1 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 1 (futureModel 7 1 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_2 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 2 (futureModel 7 2 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_3 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 3 (futureModel 7 3 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_4 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 4 (futureModel 7 4 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 (futureModel 7 5 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_6 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 6 (futureModel 7 6 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_7 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 7 (futureModel 7 7 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_8 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 8 (futureModel 7 8 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_9 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 9 (futureModel 7 9 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_10 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 10 (futureModel 7 10 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_11 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 11 (futureModel 7 11 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_12 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 12 (futureModel 7 12 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_13 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 13 (futureModel 7 13 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_14 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 14 (futureModel 7 14 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_15 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 15 (futureModel 7 15 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_16 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 16 (futureModel 7 16 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_17 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 17 (futureModel 7 17 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_18 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 18 (futureModel 7 18 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_column_7 :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      futureCheck 7 z.val (futureModel 7 z.val a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 0) (futureModel 7 (i.val + 0) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 1) (futureModel 7 (i.val + 1) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 2) (futureModel 7 (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 3) (futureModel 7 (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 4) (futureModel 7 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 5) (futureModel 7 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 6) (futureModel 7 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 7) (futureModel 7 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 8) (futureModel 7 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 9) (futureModel 7 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 10) (futureModel 7 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 11) (futureModel 7 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 12) (futureModel 7 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 13) (futureModel 7 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 14) (futureModel 7 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 15) (futureModel 7 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 16) (futureModel 7 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 17) (futureModel 7 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2), futureCheck 7 (i.val + 18) (futureModel 7 (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem future_row_8_0 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 0 (futureModel 8 0 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_1 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 1 (futureModel 8 1 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_2 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 2 (futureModel 8 2 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_3 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 3 (futureModel 8 3 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_4 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 4 (futureModel 8 4 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_5 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 5 (futureModel 8 5 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_6 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 6 (futureModel 8 6 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_7 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 7 (futureModel 8 7 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_8 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 8 (futureModel 8 8 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_9 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 9 (futureModel 8 9 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_10 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 10 (futureModel 8 10 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_11 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 11 (futureModel 8 11 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_12 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 12 (futureModel 8 12 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_13 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 13 (futureModel 8 13 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_14 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 14 (futureModel 8 14 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_15 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 15 (futureModel 8 15 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_16 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 16 (futureModel 8 16 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_17 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 17 (futureModel 8 17 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_8_18 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 8 18 (futureModel 8 18 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_column_8 :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      futureCheck 8 z.val (futureModel 8 z.val a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 0) (futureModel 8 (i.val + 0) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 1) (futureModel 8 (i.val + 1) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 2) (futureModel 8 (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 3) (futureModel 8 (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 4) (futureModel 8 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 5) (futureModel 8 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 6) (futureModel 8 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 7) (futureModel 8 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 8) (futureModel 8 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 9) (futureModel 8 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 10) (futureModel 8 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 11) (futureModel 8 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 12) (futureModel 8 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 13) (futureModel 8 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 14) (futureModel 8 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 15) (futureModel 8 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 16) (futureModel 8 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 17) (futureModel 8 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2), futureCheck 8 (i.val + 18) (futureModel 8 (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    future_row_8_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem future_row_9_0 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 0 (futureModel 9 0 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_1 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 1 (futureModel 9 1 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_2 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 2 (futureModel 9 2 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_3 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 3 (futureModel 9 3 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_4 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 4 (futureModel 9 4 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_5 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 5 (futureModel 9 5 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_6 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 6 (futureModel 9 6 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_7 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 7 (futureModel 9 7 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_8 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 8 (futureModel 9 8 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 (futureModel 9 9 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_10 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 10 (futureModel 9 10 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_11 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 11 (futureModel 9 11 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_12 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 12 (futureModel 9 12 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_13 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 13 (futureModel 9 13 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_14 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 14 (futureModel 9 14 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_15 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 15 (futureModel 9 15 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_16 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 16 (futureModel 9 16 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_17 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 17 (futureModel 9 17 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_18 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 18 (futureModel 9 18 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_column_9 :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      futureCheck 9 z.val (futureModel 9 z.val a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 0) (futureModel 9 (i.val + 0) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 1) (futureModel 9 (i.val + 1) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 2) (futureModel 9 (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 3) (futureModel 9 (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 4) (futureModel 9 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 5) (futureModel 9 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 6) (futureModel 9 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 7) (futureModel 9 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 8) (futureModel 9 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 9) (futureModel 9 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 10) (futureModel 9 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 11) (futureModel 9 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 12) (futureModel 9 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 13) (futureModel 9 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 14) (futureModel 9 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 15) (futureModel 9 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 16) (futureModel 9 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 17) (futureModel 9 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2), futureCheck 9 (i.val + 18) (futureModel 9 (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem finite_future_joint :
    ∀ (x : Fin 10) (z : Fin 19) (a b c d e f : Fin 2),
      futureCheck x.val z.val (futureModel x.val z.val a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 10 => ∀ (z : Fin 19) (a b c d e f : Fin 2), futureCheck (i.val + 0) z.val (futureModel (i.val + 0) z.val a.val b.val c.val d.val e.val f.val) = true)
    future_column_0
    (Fin.cases (motive := fun i : Fin 9 => ∀ (z : Fin 19) (a b c d e f : Fin 2), futureCheck (i.val + 1) z.val (futureModel (i.val + 1) z.val a.val b.val c.val d.val e.val f.val) = true)
    future_column_1
    (Fin.cases (motive := fun i : Fin 8 => ∀ (z : Fin 19) (a b c d e f : Fin 2), futureCheck (i.val + 2) z.val (futureModel (i.val + 2) z.val a.val b.val c.val d.val e.val f.val) = true)
    future_column_2
    (Fin.cases (motive := fun i : Fin 7 => ∀ (z : Fin 19) (a b c d e f : Fin 2), futureCheck (i.val + 3) z.val (futureModel (i.val + 3) z.val a.val b.val c.val d.val e.val f.val) = true)
    future_column_3
    (Fin.cases (motive := fun i : Fin 6 => ∀ (z : Fin 19) (a b c d e f : Fin 2), futureCheck (i.val + 4) z.val (futureModel (i.val + 4) z.val a.val b.val c.val d.val e.val f.val) = true)
    future_column_4
    (Fin.cases (motive := fun i : Fin 5 => ∀ (z : Fin 19) (a b c d e f : Fin 2), futureCheck (i.val + 5) z.val (futureModel (i.val + 5) z.val a.val b.val c.val d.val e.val f.val) = true)
    future_column_5
    (Fin.cases (motive := fun i : Fin 4 => ∀ (z : Fin 19) (a b c d e f : Fin 2), futureCheck (i.val + 6) z.val (futureModel (i.val + 6) z.val a.val b.val c.val d.val e.val f.val) = true)
    future_column_6
    (Fin.cases (motive := fun i : Fin 3 => ∀ (z : Fin 19) (a b c d e f : Fin 2), futureCheck (i.val + 7) z.val (futureModel (i.val + 7) z.val a.val b.val c.val d.val e.val f.val) = true)
    future_column_7
    (Fin.cases (motive := fun i : Fin 2 => ∀ (z : Fin 19) (a b c d e f : Fin 2), futureCheck (i.val + 8) z.val (futureModel (i.val + 8) z.val a.val b.val c.val d.val e.val f.val) = true)
    future_column_8
    (Fin.cases (motive := fun i : Fin 1 => ∀ (z : Fin 19) (a b c d e f : Fin 2), futureCheck (i.val + 9) z.val (futureModel (i.val + 9) z.val a.val b.val c.val d.val e.val f.val) = true)
    future_column_9
    (fun i : Fin 0 => Fin.elim0 i)))))))))))

private theorem lowEight_actual (q : Nat → Nat) :
    lowEight (readEight q) =
      ⟨carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7⟩ := by
  rfl

private theorem highEight_actual (q : Nat → Nat) (L : Nat)
    (hL : 8 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i)) :
    highEight (readEight q) (carry q (L - 8)) =
      ⟨carry q L, carry q (L - 1), carry q (L - 2), carry q (L - 3), carry q (L - 4), carry q (L - 5), carry q (L - 6), carry q (L - 7)⟩ := by
  have h0 : carry q L =
      (q 0 + carry q (L - 1)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 8) hL) hs).2
  have h1 : carry q (L - 1) =
      (q 1 + carry q (L - 2)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 8) hL) hs).2
  have h2 : carry q (L - 2) =
      (q 2 + carry q (L - 3)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 8) hL) hs).2
  have h3 : carry q (L - 3) =
      (q 3 + carry q (L - 4)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 8) hL) hs).2
  have h4 : carry q (L - 4) =
      (q 4 + carry q (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 8) hL) hs).2
  have h5 : carry q (L - 5) =
      (q 5 + carry q (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 8) hL) hs).2
  have h6 : carry q (L - 6) =
      (q 6 + carry q (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 6
        (Nat.lt_of_lt_of_le (by decide : 6 < 8) hL) hs).2
  have h7 : carry q (L - 7) =
      (q 7 + carry q (L - 8)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 7
        (Nat.lt_of_lt_of_le (by decide : 7 < 8) hL) hs).2
  apply eight_ext <;> simp only [highEight, readEight, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem ngEight_actual (q : Nat → Nat) (L : Nat)
    (hL : 8 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 0) :
    readEight (nextColumns q L) = ngEight (readEight q) (carry q (L - 8)) := by
  have hl := lowEight_actual q
  have hh := highEight_actual q L hL hs
  apply eight_ext
  · change nextColumns q L 0 =
      (q 0 + (lowEight (readEight q)).c0) % 10 +
      (q 0 + (highEight (readEight q) (carry q (L - 8))).c1) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 8) hL) hs hc
  · change nextColumns q L 1 =
      (q 1 + (lowEight (readEight q)).c1) % 10 +
      (q 1 + (highEight (readEight q) (carry q (L - 8))).c2) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 8) hL) hs hc
  · change nextColumns q L 2 =
      (q 2 + (lowEight (readEight q)).c2) % 10 +
      (q 2 + (highEight (readEight q) (carry q (L - 8))).c3) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 8) hL) hs hc
  · change nextColumns q L 3 =
      (q 3 + (lowEight (readEight q)).c3) % 10 +
      (q 3 + (highEight (readEight q) (carry q (L - 8))).c4) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 8) hL) hs hc
  · change nextColumns q L 4 =
      (q 4 + (lowEight (readEight q)).c4) % 10 +
      (q 4 + (highEight (readEight q) (carry q (L - 8))).c5) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 8) hL) hs hc
  · change nextColumns q L 5 =
      (q 5 + (lowEight (readEight q)).c5) % 10 +
      (q 5 + (highEight (readEight q) (carry q (L - 8))).c6) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 8) hL) hs hc
  · change nextColumns q L 6 =
      (q 6 + (lowEight (readEight q)).c6) % 10 +
      (q 6 + (highEight (readEight q) (carry q (L - 8))).c7) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 6
        (Nat.lt_of_lt_of_le (by decide : 6 < 8) hL) hs hc
  · change nextColumns q L 7 =
      (q 7 + (lowEight (readEight q)).c7) % 10 +
      (q 7 + carry q (L - 8)) % 10
    rw [hl]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 7
        (Nat.lt_of_lt_of_le (by decide : 7 < 8) hL) hs hc

private theorem gEight_actual (q : Nat → Nat) (L : Nat)
    (hL : 8 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 1) :
    readEight (nextColumns q L) = gEight (readEight q) (carry q (L - 8)) := by
  have hl := lowEight_actual q
  have hh := highEight_actual q L hL hs
  apply eight_ext
  · change nextColumns q L 0 =
      (q 0 + (lowEight (readEight q)).c0) % 10 + 1
    rw [hl]
    simpa only [Nat.sub_zero, extended, Nat.lt_irrefl, if_false, hc] using
      folded_emission_overflow q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 8) hL) hc
  · change nextColumns q L 1 =
      (q 1 + (lowEight (readEight q)).c1) % 10 +
      (q 0 + (highEight (readEight q) (carry q (L - 8))).c1) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 0
      (Nat.lt_of_lt_of_le (by decide : 0 < 8) hL) hs
    have he := folded_emission_overflow q L 1
      (Nat.lt_of_lt_of_le (by decide : 1 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 2 =
      (q 2 + (lowEight (readEight q)).c2) % 10 +
      (q 1 + (highEight (readEight q) (carry q (L - 8))).c2) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 1
      (Nat.lt_of_lt_of_le (by decide : 1 < 8) hL) hs
    have he := folded_emission_overflow q L 2
      (Nat.lt_of_lt_of_le (by decide : 2 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 3 =
      (q 3 + (lowEight (readEight q)).c3) % 10 +
      (q 2 + (highEight (readEight q) (carry q (L - 8))).c3) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 2
      (Nat.lt_of_lt_of_le (by decide : 2 < 8) hL) hs
    have he := folded_emission_overflow q L 3
      (Nat.lt_of_lt_of_le (by decide : 3 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 4 =
      (q 4 + (lowEight (readEight q)).c4) % 10 +
      (q 3 + (highEight (readEight q) (carry q (L - 8))).c4) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 3
      (Nat.lt_of_lt_of_le (by decide : 3 < 8) hL) hs
    have he := folded_emission_overflow q L 4
      (Nat.lt_of_lt_of_le (by decide : 4 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 5 =
      (q 5 + (lowEight (readEight q)).c5) % 10 +
      (q 4 + (highEight (readEight q) (carry q (L - 8))).c5) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 4
      (Nat.lt_of_lt_of_le (by decide : 4 < 8) hL) hs
    have he := folded_emission_overflow q L 5
      (Nat.lt_of_lt_of_le (by decide : 5 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 6 =
      (q 6 + (lowEight (readEight q)).c6) % 10 +
      (q 5 + (highEight (readEight q) (carry q (L - 8))).c6) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 5
      (Nat.lt_of_lt_of_le (by decide : 5 < 8) hL) hs
    have he := folded_emission_overflow q L 6
      (Nat.lt_of_lt_of_le (by decide : 6 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 7 =
      (q 7 + (lowEight (readEight q)).c7) % 10 +
      (q 6 + (highEight (readEight q) (carry q (L - 8))).c7) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 6
      (Nat.lt_of_lt_of_le (by decide : 6 < 8) hL) hs
    have he := folded_emission_overflow q L 7
      (Nat.lt_of_lt_of_le (by decide : 7 < 8) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he

private theorem physical_future_joint_support
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 8 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hg : carry (Q U L) L = 1)
    (h0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) i ≤ 9)
    (hUzero : U 0 = 1) (hUone : U 1 = 7) (hUtwo : U 2 = 15)
    (hUthree : U 3 = 10) (hUfour : U 4 = 9)
    (hUfive : U 5 = 9) (hUsix : U 6 ≤ 9)
    (hIncoming : IncomingSupport (U 6) (U 7)) :
    JointSupport (U 6) (U 7) := by
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have hQad : Admissible L (Q U L) := by
    simpa only [Q, nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R U L) L hR
  let B := nextColumns (Q U L) L
  let C := nextColumns B (L + 1)
  let D := nextColumns C (L + 1)
  have hB : Admissible (L + 1) B := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next (Q U L) L hQad
  have hC : Admissible (L + 1) C := by
    simpa only [nextWidth, B, h0, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have hLg : 8 ≤ L + 1 := Nat.le_trans hL (Nat.le_succ L)
  let x : Fin 10 := ⟨U 6, Nat.lt_succ_of_le hUsix⟩
  let z : Fin 19 := ⟨U 7, Nat.lt_succ_of_le
    (hU.2.2.1 7 (Nat.lt_of_lt_of_le (by decide : 7 < 8) hL))⟩
  let a : Fin 2 := ⟨carry U (L - 8), Nat.lt_succ_of_le
    (carry_bounded U L hU.2.2.1 (L - 8) (Nat.sub_le L 8))⟩
  let b : Fin 2 := ⟨carry (T U L) (L - 8), Nat.lt_succ_of_le
    (carry_bounded (T U L) L hT.2.2.1 (L - 8) (Nat.sub_le L 8))⟩
  let c : Fin 2 := ⟨carry (R U L) (L - 8), Nat.lt_succ_of_le
    (carry_bounded (R U L) L hR.2.2.1 (L - 8) (Nat.sub_le L 8))⟩
  let d : Fin 2 := ⟨carry (Q U L) (L - 8), Nat.lt_succ_of_le
    (carry_bounded (Q U L) L hQad.2.2.1 (L - 8) (Nat.sub_le L 8))⟩
  let e : Fin 2 := ⟨carry B ((L + 1) - 8), Nat.lt_succ_of_le
    (carry_bounded B (L + 1) hB.2.2.1 ((L + 1) - 8)
      (Nat.sub_le (L + 1) 8))⟩
  let f : Fin 2 := ⟨carry C ((L + 1) - 8), Nat.lt_succ_of_le
    (carry_bounded C (L + 1) hC.2.2.1 ((L + 1) - 8)
      (Nat.sub_le (L + 1) 8))⟩
  have hseed : readEight U = seedEight x.val z.val := by
    apply eight_ext
    · exact hUzero
    · exact hUone
    · exact hUtwo
    · exact hUthree
    · exact hUfour
    · exact hUfive
    · rfl
    · rfl
  have hTread := ngEight_actual U L hL hU.2.2.2.1 hcU
  change readEight (T U L) = ngEight (readEight U) a.val at hTread
  rw [hseed] at hTread
  have hRread := ngEight_actual (T U L) L hL hT.2.2.2.1 hcT
  change readEight (R U L) = ngEight (readEight (T U L)) b.val at hRread
  rw [hTread] at hRread
  have hQread := ngEight_actual (R U L) L hL hR.2.2.2.1 hcR
  change readEight (Q U L) = ngEight (readEight (R U L)) c.val at hQread
  rw [hRread] at hQread
  have hBread := gEight_actual (Q U L) L hL hQad.2.2.2.1 hg
  change readEight B = gEight (readEight (Q U L)) d.val at hBread
  rw [hQread] at hBread
  have hCread := ngEight_actual B (L + 1) hLg hB.2.2.2.1 h0
  change readEight C = ngEight (readEight B) e.val at hCread
  rw [hBread] at hCread
  have hDread := ngEight_actual C (L + 1) hLg hC.2.2.2.1 h1
  change readEight D = ngEight (readEight C) f.val at hDread
  rw [hCread] at hDread
  have hDsmall : SmallEight (readEight D) := by
    exact ⟨hsmall 0 (Nat.lt_of_lt_of_le (by decide : 0 < 8) hLg),
      hsmall 1 (Nat.lt_of_lt_of_le (by decide : 1 < 8) hLg),
      hsmall 2 (Nat.lt_of_lt_of_le (by decide : 2 < 8) hLg),
      hsmall 3 (Nat.lt_of_lt_of_le (by decide : 3 < 8) hLg),
      hsmall 4 (Nat.lt_of_lt_of_le (by decide : 4 < 8) hLg),
      hsmall 5 (Nat.lt_of_lt_of_le (by decide : 5 < 8) hLg),
      hsmall 6 (Nat.lt_of_lt_of_le (by decide : 6 < 8) hLg),
      hsmall 7 (Nat.lt_of_lt_of_le (by decide : 7 < 8) hLg)⟩
  rw [hDread] at hDsmall
  have hcheck := finite_future_joint x z a b c d e f
  exact futureCheck_sound x.val z.val
    (futureModel x.val z.val a.val b.val c.val d.val e.val f.val)
    hcheck hIncoming hDsmall

private theorem six_or_seven (L : Nat) (h : 6 ≤ L) : L = 6 ∨ 7 ≤ L := by
  omega

private theorem second_predecessor_index (t : Nat) (ht : 5 ≤ t) :
    t - 2 + 1 = t - 1 := by
  omega

private theorem actual_width_six_age
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hL : 6 ≤ L) : 5 ≤ t := by
  obtain ⟨f, N, hf, _hlower, hupper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨hwidth, _hcolumns⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) f d N L hf hcan
  omega

private theorem grand_width_seven
    (A : Nat → Nat) (V : Nat) (hA : Admissible V A) (hV : 6 ≤ V)
    (hAone : A 1 = 16) (hAfour : A 4 = 7) : 7 ≤ V := by
  rcases six_or_seven V hV with hV6 | hV7
  · have hs := hA.2.2.2.1 1 (Nat.lt_of_lt_of_le (by decide : 1 < 6) hV)
    have h14 : A 1 = A 4 := by simpa only [hV6] using hs
    exact False.elim ((by decide : (16 : Nat) ≠ 7)
      (hAone.symm.trans (h14.trans hAfour)))
  · exact hV7

private theorem seven_delayed_lower (z a : Nat) (ha : a ≤ 1) :
    7 ≤ (z + 0) % 10 + (7 + a) % 10 := by
  omega

private theorem grand_incoming_fifth_lower
    (A : Nat → Nat) (V : Nat) (hA : Admissible V A) (hV : 7 ≤ V)
    (hg : carry A V = 1) (hAfour : A 4 = 7)
    (hAlow5 : carry A 5 = 0) :
    7 ≤ nextColumns A V 5 := by
  have hi4 : 4 < V := Nat.lt_of_lt_of_le (by decide : 4 < 7) hV
  have hi5 : 5 < V := Nat.lt_of_lt_of_le (by decide : 5 < 7) hV
  have hindex4 : V - 1 - 4 = V - 5 := Nat.sub_sub V 1 4
  have hDelay := folded_delay_update A V 4 hi4 hA.2.2.2.1
  have hDelay' : extended A V (V - 5) =
      (7 + carry A (V - 5)) % 10 := by
    simpa only [hindex4, hAfour] using hDelay
  have hEmit := folded_emission_overflow A V 5 hi5 hg
  rw [hAlow5, hDelay'] at hEmit
  rw [hEmit]
  exact seven_delayed_lower (A 5) (carry A (V - 5))
    (carry_bounded A V hA.2.2.1 (V - 5) (Nat.sub_le V 5))

private theorem first_five_coordinates (q : Nat → Nat) (a b c d e : Nat)
    (h : [q 0, q 1, q 2, q 3, q 4] = [a, b, c, d, e]) :
    q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d ∧ q 4 = e := by
  have h0 := List.cons.inj h
  have h1 := List.cons.inj h0.2
  have h2 := List.cons.inj h1.2
  have h3 := List.cons.inj h2.2
  have h4 := List.cons.inj h3.2
  exact ⟨h0.1, h1.1, h2.1, h3.1, h4.1⟩

private theorem incoming_nine_forces_ten
    (z v u a : Nat) (hz : z ≤ 18) (hv : v ≤ 1) (hl : 7 ≤ z)
    (hu : u = (z + 1) / 10) (ha : a = (z + v) / 10)
    (he : 9 + 10 * (u + 1) = z + 18 + a) :
    z = 10 ∧ u = 1 ∧ a = 1 := by
  have hu_cases : u = 0 ∨ u = 1 := by omega
  have ha_cases : a = 0 ∨ a = 1 := by omega
  rcases hu_cases with rfl | rfl <;>
    rcases ha_cases with rfl | rfl <;> omega

private theorem incoming_ten_from_seven
    (z v u a : Nat) (hz : z ≤ 18) (hv : v ≤ 1)
    (hu : u = z / 10) (ha : a = (z + v) / 10)
    (he : 10 + 10 * u = z + 7 + a) :
    z = 3 ∨ z = 12 := by
  have hu_cases : u = 0 ∨ u = 1 := by omega
  have ha_cases : a = 0 ∨ a = 1 := by omega
  rcases hu_cases with rfl | rfl <;>
    rcases ha_cases with rfl | rfl <;> omega

private theorem incoming_nine_seventh_data
    (P : Nat → Nat) (W : Nat) (hP : Admissible W P) (hW : 7 ≤ W)
    (hg : carry P W = 1) (hPfour : P 4 = 17)
    (hPlow5 : carry P 5 = 1) (hPhigh4 : carry P (W - 4) = 1)
    (hCurrentFive : nextColumns P W 5 = 9) (hPfiveLower : 7 ≤ P 5) :
    P 5 = 10 ∧ carry P 6 = 1 ∧
      nextColumns P W 6 = (P 6 + 1) % 10 + carry P (W - 6) := by
  have hi5 : 5 < W := Nat.lt_of_lt_of_le (by decide : 5 < 7) hW
  have hi6 : 6 < W := Nat.lt_of_lt_of_le (by decide : 6 < 7) hW
  have hindex4 : W - 5 + 1 = W - 4 := by omega
  have hindex5 : W - 1 - 5 = W - 6 := Nat.sub_sub W 1 5
  have hEq := next_column_overflow_interior P W 5
    (by decide) hi5 hP.2.2.2.1 hg
  rw [show 5 - 1 = 4 from rfl, hindex4,
    hCurrentFive, hPfour, hPlow5, hPhigh4] at hEq
  have hEq' :
      9 + 10 * (carry P 6 + 1) =
        P 5 + 18 + carry P (W - 5) := by
    simpa only [Nat.add_assoc (P 5) 17 1] using hEq
  have hLow6 : carry P 6 = (P 5 + 1) / 10 := by
    change (P 5 + carry P 5) / 10 = (P 5 + 1) / 10
    rw [hPlow5]
  have hHigh5 := (folded_carry_transition P W 5 hi5 hP.2.2.2.1).2
  rw [hindex5] at hHigh5
  have hHigh6Bound :=
    carry_bounded P W hP.2.2.1 (W - 6) (Nat.sub_le W 6)
  obtain ⟨hPfive, hPlow6, _hPhigh5⟩ :=
    incoming_nine_forces_ten (P 5) (carry P (W - 6))
      (carry P 6) (carry P (W - 5))
      (hP.2.2.1 5 hi5) hHigh6Bound hPfiveLower hLow6 hHigh5 hEq'
  have hDelay := folded_delay_update P W 5 hi5 hP.2.2.2.1
  rw [hindex5, hPfive] at hDelay
  have hMod : (10 + carry P (W - 6)) % 10 = carry P (W - 6) := by
    omega
  rw [hMod] at hDelay
  have hEmit := folded_emission_overflow P W 6 hi6 hg
  rw [hPlow6, hDelay] at hEmit
  exact ⟨hPfive, hPlow6, hEmit⟩

private theorem grand_incoming_fifth_cases
    (A : Nat → Nat) (V : Nat) (hA : Admissible V A) (hV : 7 ≤ V)
    (hg : carry A V = 1) (hAfour : A 4 = 7)
    (hAlow5 : carry A 5 = 0) (hAhigh4 : carry A (V - 4) = 0)
    (hCurrentFive : nextColumns A V 5 = 10) :
    A 5 = 3 ∨ A 5 = 12 := by
  have hi5 : 5 < V := Nat.lt_of_lt_of_le (by decide : 5 < 7) hV
  have hindex4 : V - 5 + 1 = V - 4 := by omega
  have hindex5 : V - 1 - 5 = V - 6 := Nat.sub_sub V 1 5
  have hEq := next_column_overflow_interior A V 5
    (by decide) hi5 hA.2.2.2.1 hg
  rw [show 5 - 1 = 4 from rfl, hindex4,
    hCurrentFive, hAfour, hAlow5, hAhigh4] at hEq
  have hEq' : 10 + 10 * carry A 6 = A 5 + 7 + carry A (V - 5) := by
    simpa only [Nat.add_zero] using hEq
  have hLow6 : carry A 6 = A 5 / 10 := by
    change (A 5 + carry A 5) / 10 = A 5 / 10
    rw [hAlow5, Nat.add_zero]
  have hHigh5 := (folded_carry_transition A V 5 hi5 hA.2.2.2.1).2
  rw [hindex5] at hHigh5
  have hHigh6Bound :=
    carry_bounded A V hA.2.2.1 (V - 6) (Nat.sub_le V 6)
  have hAfive := incoming_ten_from_seven (A 5) (carry A (V - 6))
    (carry A 6) (carry A (V - 5))
    (hA.2.2.1 5 hi5) hHigh6Bound hLow6 hHigh5 hEq'
  exact hAfive

private theorem seven_or_eight (V : Nat) (h : 7 ≤ V) : V = 7 ∨ 8 ≤ V := by
  omega

private theorem grand_width_eight
    (A : Nat → Nat) (V : Nat) (hA : Admissible V A) (hV : 7 ≤ V)
    (hAone : A 1 = 16) (hAfive : A 5 = 3 ∨ A 5 = 12) : 8 ≤ V := by
  rcases seven_or_eight V hV with hV7 | hV8
  · have hs := hA.2.2.2.1 1
      (Nat.lt_of_lt_of_le (by decide : 1 < 7) hV)
    have h15 : A 1 = A 5 := by simpa only [hV7] using hs
    rcases hAfive with h3 | h12
    · exact False.elim ((by decide : (16 : Nat) ≠ 3)
        (hAone.symm.trans (h15.trans h3)))
    · exact False.elim ((by decide : (16 : Nat) ≠ 12)
        (hAone.symm.trans (h15.trans h12)))
  · exact hV8

private theorem same_two_growing_joint_incoming
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 6 ≤ V) (hW : 7 ≤ W) (hWV : W = V + 1) (_hLW : L = W + 1)
    (hAzero : A 0 = 9) (hAone : A 1 = 16) (hAtwo : A 2 = 11)
    (hAthree : A 3 = 9) (hAfour : A 4 = 7) (hPfour : P 4 = 17)
    (hgA : carry A V = 1) (hgP : carry P W = 1)
    (hAlow5 : carry A 5 = 0) (hAhigh4 : carry A (V - 4) = 0)
    (hPlow5 : carry P 5 = 1) (hPhigh4 : carry P (W - 4) = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hUfive : U 5 = 9) (hUsix : U 6 ≤ 9) :
    IncomingSupport (U 6) (U 7) := by
  have hVseven := grand_width_seven A V hA hV hAone hAfour
  have hi5A : 5 < V := Nat.lt_of_lt_of_le (by decide : 5 < 7) hVseven
  have hi5P : 5 < W := Nat.lt_of_lt_of_le (by decide : 5 < 7) hW
  have hAPfive := hAP 5 (Nat.lt_trans hi5A (Nat.lt_succ_self V))
  have hPUfive := hPU 5 (Nat.lt_trans hi5P (Nat.lt_succ_self W))
  have hPfiveLower : 7 ≤ P 5 := by
    rw [← hAPfive]
    exact grand_incoming_fifth_lower A V hA hVseven hgA hAfour hAlow5
  obtain ⟨hPfive, _hPlow6, _hPemit6⟩ :=
    incoming_nine_seventh_data P W hP hW hgP hPfour hPlow5 hPhigh4
      (hPUfive.trans hUfive) hPfiveLower
  have hAfive := grand_incoming_fifth_cases A V hA hVseven hgA
    hAfour hAlow5 hAhigh4 (hAPfive.trans hPfive)
  have hVeight := grand_width_eight A V hA hVseven hAone hAfive
  have hWeight : 8 ≤ W := by
    rw [hWV]
    exact Nat.le_trans hVeight (Nat.le_succ V)
  have hVnext : 8 ≤ V + 1 := Nat.le_trans hVeight (Nat.le_succ V)
  have hWnext : 8 ≤ W + 1 := Nat.le_trans hWeight (Nat.le_succ W)
  let x : Fin 19 := ⟨A 6, Nat.lt_succ_of_le
    (hA.2.2.1 6 (Nat.lt_of_lt_of_le (by decide : 6 < 8) hVeight))⟩
  let y : Fin 19 := ⟨A 7, Nat.lt_succ_of_le
    (hA.2.2.1 7 (Nat.lt_of_lt_of_le (by decide : 7 < 8) hVeight))⟩
  let a : Fin 2 := ⟨carry A (V - 8), Nat.lt_succ_of_le
    (carry_bounded A V hA.2.2.1 (V - 8) (Nat.sub_le V 8))⟩
  let b : Fin 2 := ⟨carry P (W - 8), Nat.lt_succ_of_le
    (carry_bounded P W hP.2.2.1 (W - 8) (Nat.sub_le W 8))⟩
  have hAread : readEight A = grandSeed (A 5) x.val y.val := by
    apply eight_ext
    · exact hAzero
    · exact hAone
    · exact hAtwo
    · exact hAthree
    · exact hAfour
    · rfl
    · rfl
    · rfl
  have hAPread : readEight (nextColumns A V) = readEight P := by
    apply eight_ext
    · exact hAP 0 (Nat.lt_of_lt_of_le (by decide : 0 < 8) hVnext)
    · exact hAP 1 (Nat.lt_of_lt_of_le (by decide : 1 < 8) hVnext)
    · exact hAP 2 (Nat.lt_of_lt_of_le (by decide : 2 < 8) hVnext)
    · exact hAP 3 (Nat.lt_of_lt_of_le (by decide : 3 < 8) hVnext)
    · exact hAP 4 (Nat.lt_of_lt_of_le (by decide : 4 < 8) hVnext)
    · exact hAP 5 (Nat.lt_of_lt_of_le (by decide : 5 < 8) hVnext)
    · exact hAP 6 (Nat.lt_of_lt_of_le (by decide : 6 < 8) hVnext)
    · exact hAP 7 (Nat.lt_of_lt_of_le (by decide : 7 < 8) hVnext)
  have hPread : readEight P = gEight (readEight A) a.val :=
    hAPread.symm.trans (gEight_actual A V hVeight hA.2.2.2.1 hgA)
  rw [hAread] at hPread
  have hPUread : readEight (nextColumns P W) = readEight U := by
    apply eight_ext
    · exact hPU 0 (Nat.lt_of_lt_of_le (by decide : 0 < 8) hWnext)
    · exact hPU 1 (Nat.lt_of_lt_of_le (by decide : 1 < 8) hWnext)
    · exact hPU 2 (Nat.lt_of_lt_of_le (by decide : 2 < 8) hWnext)
    · exact hPU 3 (Nat.lt_of_lt_of_le (by decide : 3 < 8) hWnext)
    · exact hPU 4 (Nat.lt_of_lt_of_le (by decide : 4 < 8) hWnext)
    · exact hPU 5 (Nat.lt_of_lt_of_le (by decide : 5 < 8) hWnext)
    · exact hPU 6 (Nat.lt_of_lt_of_le (by decide : 6 < 8) hWnext)
    · exact hPU 7 (Nat.lt_of_lt_of_le (by decide : 7 < 8) hWnext)
  have hUread : readEight U = gEight (readEight P) b.val :=
    hPUread.symm.trans (gEight_actual P W hWeight hP.2.2.2.1 hgP)
  rw [hPread] at hUread
  have hcheck : incomingCheck (incomingModel (A 5) x.val y.val a.val b.val) = true := by
    rcases hAfive with h3 | h12
    · rw [h3]
      exact finite_incoming_three x y a b
    · rw [h12]
      exact finite_incoming_twelve x y a b
  have hActualCheck : incomingCheck (readEight U) = true := by
    rw [hUread]
    exact hcheck
  exact incomingCheck_sound (readEight U) hActualCheck hUfive hUsix

private theorem canonical_two_growing_joint_incoming
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hLsix : 6 ≤ L)
    (hUzero : columnSum d L 0 = 1) (hUone : columnSum d L 1 = 7)
    (hUtwo : columnSum d L 2 = 15) (hUthree : columnSum d L 3 = 10)
    (hUfour : columnSum d L 4 = 9) (hUfive : columnSum d L 5 = 9)
    (hUsix : columnSum d L 6 ≤ 9) :
    IncomingSupport (columnSum d L 6) (columnSum d L 7) := by
  obtain ⟨p, W, hp⟩ := canonical_exists
    (orbit 196 (t - 1)) (orbit_positive 196 (by decide) (t - 1))
  obtain ⟨a, V, ha⟩ := canonical_exists
    (orbit 196 (t - 2)) (orbit_positive 196 (by decide) (t - 2))
  have hhistory := P196.Direct196Nongrowth.TenFifthSamePredecessors.actual196_history
    t a p d V W L 9 ha hp hcan hLsix (by decide) (by decide)
    (by simp only [hUzero, hUone, hUtwo, hUthree, hUfour])
  obtain ⟨hVsix, hWseven, hWV, hLW, hpredPrefix, hgrandPrefix,
    hgrandGrow, hpredGrow,
    _hGrandLow1, _hGrandLow2, _hGrandLow3, _hGrandLow4, hGrandLow5,
    _hGrandHigh1, _hGrandHigh2, _hGrandHigh3, hGrandHigh4,
    _hPredLow1, _hPredLow2, _hPredLow3, _hPredLow4, hPredLow5,
    _hPredHigh1, _hPredHigh2, _hPredHigh3, hPredHigh4⟩ := hhistory
  obtain ⟨hA0, hA1, hA2, hA3, hA4⟩ :=
    first_five_coordinates (columnSum a V) 9 16 11 9 7 hgrandPrefix
  obtain ⟨_hP0, _hP1, _hP2, _hP3, hP4⟩ :=
    first_five_coordinates (columnSum p W) 10 6 9 1 17 hpredPrefix
  have hPredAd : Admissible W (columnSum p W) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
  have hGrandAd : Admissible V (columnSum a V) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
  have htime : t - 1 + 1 = t := Nat.sub_add_cancel ht
  have horbit := LychrelCertificates.orbit_add 196 (t - 1) 1
  rw [htime] at horbit
  have hstep : step (orbit 196 (t - 1)) = orbit 196 t := by
    change orbit (orbit 196 (t - 1)) 1 = orbit 196 t
    exact horbit.symm
  have htarget : Canonical (step (orbit 196 (t - 1))) d L := by
    rw [hstep]
    exact hcan
  have hnextCan :
      Canonical (step (orbit 196 (t - 1)))
        (extended (columnSum p W) W) (W + 1) :=
    canonical_next_overflow (orbit 196 (t - 1)) p W hp hpredGrow
  have hnextRow : nextColumns (columnSum p W) W =
      columnSum (extended (columnSum p W) W) (W + 1) := by
    funext i
    simp only [nextColumns, hpredGrow, Nat.one_ne_zero, if_false]
  obtain ⟨_hNextWidth, hNextColumns⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (step (orbit 196 (t - 1))) (extended (columnSum p W) W) d
      (W + 1) L hnextCan htarget
  have hPU : ∀ i, i < W + 1 →
      nextColumns (columnSum p W) W i = columnSum d L i := by
    intro i hi
    rw [hnextRow]
    exact hNextColumns i hi
  have hAge : 5 ≤ t := actual_width_six_age t d L hcan hLsix
  have htimeGrand := second_predecessor_index t hAge
  have horbitGrand := LychrelCertificates.orbit_add 196 (t - 2) 1
  rw [htimeGrand] at horbitGrand
  have hstepGrand : step (orbit 196 (t - 2)) = orbit 196 (t - 1) := by
    change orbit (orbit 196 (t - 2)) 1 = orbit 196 (t - 1)
    exact horbitGrand.symm
  have htargetGrand : Canonical (step (orbit 196 (t - 2))) p W := by
    rw [hstepGrand]
    exact hp
  have hnextCanGrand :
      Canonical (step (orbit 196 (t - 2)))
        (extended (columnSum a V) V) (V + 1) :=
    canonical_next_overflow (orbit 196 (t - 2)) a V ha hgrandGrow
  have hnextRowGrand : nextColumns (columnSum a V) V =
      columnSum (extended (columnSum a V) V) (V + 1) := by
    funext i
    simp only [nextColumns, hgrandGrow, Nat.one_ne_zero, if_false]
  obtain ⟨_hNextWidthGrand, hNextColumnsGrand⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (step (orbit 196 (t - 2))) (extended (columnSum a V) V) p
      (V + 1) W hnextCanGrand htargetGrand
  have hAP : ∀ i, i < V + 1 →
      nextColumns (columnSum a V) V i = columnSum p W i := by
    intro i hi
    rw [hnextRowGrand]
    exact hNextColumnsGrand i hi
  exact same_two_growing_joint_incoming (columnSum a V) (columnSum p W)
    (columnSum d L) V W L hGrandAd hPredAd hVsix hWseven hWV hLW
    hA0 hA1 hA2 hA3 hA4 hP4 hgrandGrow hpredGrow
    hGrandLow5 hGrandHigh4 hPredLow5 hPredHigh4 hAP hPU hUfive hUsix

private theorem canonical_growth_three_small
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (step (step (step (step n))))) :
    ∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns (columnSum d L) L)
        (L + 1)) (L + 1) i ≤ 9 := by
  have hc : Canonical (step n) (extended (columnSum d L) L) (L + 1) :=
    canonical_next_overflow n d L hcan hg
  have hpost : nextColumns (columnSum d L) L =
      columnSum (extended (columnSum d L) L) (L + 1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  have hsmall := canonical_three_nongrowth_small (step n)
    (extended (columnSum d L) L) (L + 1) hc
    (by simpa only [hpost] using h0)
    (by simpa only [hpost] using h1)
    (by simpa only [hpost] using h2) hpal
  simpa only [hpost] using hsmall

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

theorem actual196_0001000_ten_ninth_nine_eighth_joint_support
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 = 9 → columnSum d L 5 = 9 →
    (columnSum d L 6 = 0 ∧ columnSum d L 7 = 9) ∨
    (columnSum d L 6 = 0 ∧ columnSum d L 7 = 15) ∨
    (columnSum d L 6 = 0 ∧ columnSum d L 7 = 16) ∨
    (columnSum d L 6 = 0 ∧ columnSum d L 7 = 17) ∨
    (columnSum d L 6 = 0 ∧ columnSum d L 7 = 18) ∨
    (columnSum d L 6 = 1 ∧ columnSum d L 7 = 5) ∨
    (columnSum d L 6 = 1 ∧ columnSum d L 7 = 6) ∨
    (columnSum d L 6 = 4 ∧ columnSum d L 7 = 4) ∨
    (columnSum d L 6 = 4 ∧ columnSum d L 7 = 7) ∨
    (columnSum d L 6 = 4 ∧ columnSum d L 7 = 8) ∨
    (columnSum d L 6 = 4 ∧ columnSum d L 7 = 9) ∨
    (columnSum d L 6 = 8 ∧ columnSum d L 7 = 8) ∨
    (columnSum d L 6 = 8 ∧ columnSum d L 7 = 9) ∨
    (columnSum d L 6 = 8 ∧ columnSum d L 7 = 14) ∨
    (columnSum d L 6 = 8 ∧ columnSum d L 7 = 15) ∨
    (columnSum d L 6 = 8 ∧ columnSum d L 7 = 16) ∨
    (columnSum d L 6 = 8 ∧ columnSum d L 7 = 17) ∨
    (columnSum d L 6 = 9 ∧ columnSum d L 7 = 9) := by
  intro hUfour hUfive
  have hBoundary :=
    OuterElevenTenNinthCarryBoundary.actual196_0001000_ten_ninth_carry_boundary
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  have hBounds : 8 ≤ L ∧ columnSum d L 6 ≤ 9 := by
    rcases hBoundary with hsmall | hlarge
    · rw [hUfour] at hsmall
      exact False.elim ((by decide : ¬ (9 : Nat) ≤ 8) hsmall)
    · exact ⟨hlarge.2.1, hlarge.2.2.1⟩
  obtain ⟨hLeight, hUsix⟩ := hBounds
  have hres := OuterElevenActual196Residual.actual196_0001000_residual
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal
  have hprefix : 4 ≤ L ∧ columnSum d L 0 = 1 ∧
      columnSum d L 1 = 7 ∧ columnSum d L 2 = 15 := by
    rcases hres with hzero | htwo | hnine
    · exact False.elim ((by decide : (0 : Nat) ≠ 2) (hzero.1.symm.trans hQone))
    · obtain ⟨_, hLfour, hUzero, hUone, hUtwo, _⟩ := htwo
      exact ⟨hLfour, hUzero, hUone, hUtwo⟩
    · exact False.elim ((by decide : (9 : Nat) ≠ 2) (hnine.symm.trans hQone))
  obtain ⟨_hLfour, hUzero, hUone, hUtwo⟩ := hprefix
  have hU : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hIncoming : IncomingSupport (columnSum d L 6) (columnSum d L 7) :=
    canonical_two_growing_joint_incoming t ht d L hcan
      (Nat.le_trans (by decide : 6 ≤ 8) hLeight)
      hUzero hUone hUtwo hUthree hUfour hUfive hUsix
  have hpal7 :
      Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
    simpa only [seven_index t, orbit] using hpal
  let n := orbit 196 t
  have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
    funext i
    simp only [T, nextColumns, hcU, if_true]
  have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
    funext i
    simp only [R, nextColumns, hcT, if_true]
  have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
    funext i
    simp only [Q, nextColumns, hcR, if_true]
  have hcanT : Canonical (step n) (DecimalDigits.output (columnSum d L)) L :=
    canonical_next_no_overflow n d L hcan hcU
  have hcanR : Canonical (step (step n)) (DecimalDigits.output (T (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step n) (DecimalDigits.output (columnSum d L)) L hcanT
      (by rw [← hTrow]; exact hcT)
    simpa only [← hTrow] using h
  have hcanQ : Canonical (step (step (step n)))
      (DecimalDigits.output (R (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (step n))
      (DecimalDigits.output (T (columnSum d L) L)) L hcanR
      (by rw [← hRrow]; exact hcR)
    simpa only [← hRrow] using h
  have hsmall :
      ∀ i, i < L + 1 →
        nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
          (L + 1)) (L + 1) i ≤ 9 := by
    have h := canonical_growth_three_small
      (step (step (step n))) (DecimalDigits.output (R (columnSum d L) L)) L
      hcanQ
      (by rw [← hQrow]; exact hg)
      (by rw [← hQrow]; exact h0)
      (by rw [← hQrow]; exact h1)
      (by rw [← hQrow]; exact h2)
      hpal7
    simpa only [← hQrow] using h
  exact physical_future_joint_support (columnSum d L) L hU hLeight
    hcU hcT hcR hg h0 h1 hsmall hUzero hUone hUtwo hUthree hUfour hUfive hUsix
    hIncoming

#print axioms actual196_0001000_ten_ninth_nine_eighth_joint_support

end P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNineEighthJoint
