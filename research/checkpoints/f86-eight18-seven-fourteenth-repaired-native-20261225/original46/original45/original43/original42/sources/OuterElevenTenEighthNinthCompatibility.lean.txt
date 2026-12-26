import P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

/-! SOURCE_ONLY_UNCOMPILED.
Necessary restrictions on the U4=9,U5=8 branch of the SAME actual196 history.
The accepted EightContinuation supplies the SAME two growing predecessors.
Two incoming and six future ten-coordinate models are joined at the SAME U9.
Four (U7,U8) pairs are excluded; two other pairs force U9=9.
No finite prefix is asserted to be a full word or a reachable orbit witness.
Only the accepted EightContinuation module is imported. The earlier uncompiled
35-pair EightEighth draft is a source-composition reference, not a dependency.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEighthNinthCompatibility

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private structure Ten where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat
  c8 : Nat
  c9 : Nat

private theorem ten_ext (p q : Ten)
    (h0 : p.c0 = q.c0)
    (h1 : p.c1 = q.c1)
    (h2 : p.c2 = q.c2)
    (h3 : p.c3 = q.c3)
    (h4 : p.c4 = q.c4)
    (h5 : p.c5 = q.c5)
    (h6 : p.c6 = q.c6)
    (h7 : p.c7 = q.c7)
    (h8 : p.c8 = q.c8)
    (h9 : p.c9 = q.c9) : p = q := by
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
  cases h8
  cases h9
  rfl

private def readTen (q : Nat → Nat) : Ten :=
  ⟨q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9⟩

private theorem readTen_congr (p q : Nat → Nat)
    (h : ∀ i, i < 10 → p i = q i) : readTen p = readTen q := by
  apply ten_ext
  · exact h 0 (by decide)
  · exact h 1 (by decide)
  · exact h 2 (by decide)
  · exact h 3 (by decide)
  · exact h 4 (by decide)
  · exact h 5 (by decide)
  · exact h 6 (by decide)
  · exact h 7 (by decide)
  · exact h 8 (by decide)
  · exact h 9 (by decide)

private def seedTen (x y z : Nat) : Ten := ⟨1, 7, 15, 10, 9, 8, 3, x, y, z⟩

private def grandSeed (x a8 a9 : Nat) : Ten := ⟨9, 16, 11, 9, 7, 2, 9, x + 7, a8, a9⟩

private def lowTen (p : Ten) : Ten :=
  let l0 := 0
  let l1 := (p.c0 + l0) / 10
  let l2 := (p.c1 + l1) / 10
  let l3 := (p.c2 + l2) / 10
  let l4 := (p.c3 + l3) / 10
  let l5 := (p.c4 + l4) / 10
  let l6 := (p.c5 + l5) / 10
  let l7 := (p.c6 + l6) / 10
  let l8 := (p.c7 + l7) / 10
  let l9 := (p.c8 + l8) / 10
  ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩

private def highTen (p : Ten) (a : Nat) : Ten :=
  let h9 := (p.c9 + a) / 10
  let h8 := (p.c8 + h9) / 10
  let h7 := (p.c7 + h8) / 10
  let h6 := (p.c6 + h7) / 10
  let h5 := (p.c5 + h6) / 10
  let h4 := (p.c4 + h5) / 10
  let h3 := (p.c3 + h4) / 10
  let h2 := (p.c2 + h3) / 10
  let h1 := (p.c1 + h2) / 10
  let h0 := (p.c0 + h1) / 10
  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private def ngTen (p : Ten) (a : Nat) : Ten :=
  let l := lowTen p
  let h := highTen p a
  ⟨(p.c0 + l.c0) % 10 + (p.c0 + h.c1) % 10,
    (p.c1 + l.c1) % 10 + (p.c1 + h.c2) % 10,
    (p.c2 + l.c2) % 10 + (p.c2 + h.c3) % 10,
    (p.c3 + l.c3) % 10 + (p.c3 + h.c4) % 10,
    (p.c4 + l.c4) % 10 + (p.c4 + h.c5) % 10,
    (p.c5 + l.c5) % 10 + (p.c5 + h.c6) % 10,
    (p.c6 + l.c6) % 10 + (p.c6 + h.c7) % 10,
    (p.c7 + l.c7) % 10 + (p.c7 + h.c8) % 10,
    (p.c8 + l.c8) % 10 + (p.c8 + h.c9) % 10,
    (p.c9 + l.c9) % 10 + (p.c9 + a) % 10⟩

private def gTen (p : Ten) (a : Nat) : Ten :=
  let l := lowTen p
  let h := highTen p a
  ⟨(p.c0 + l.c0) % 10 + 1,
    (p.c1 + l.c1) % 10 + (p.c0 + h.c1) % 10,
    (p.c2 + l.c2) % 10 + (p.c1 + h.c2) % 10,
    (p.c3 + l.c3) % 10 + (p.c2 + h.c3) % 10,
    (p.c4 + l.c4) % 10 + (p.c3 + h.c4) % 10,
    (p.c5 + l.c5) % 10 + (p.c4 + h.c5) % 10,
    (p.c6 + l.c6) % 10 + (p.c5 + h.c6) % 10,
    (p.c7 + l.c7) % 10 + (p.c6 + h.c7) % 10,
    (p.c8 + l.c8) % 10 + (p.c7 + h.c8) % 10,
    (p.c9 + l.c9) % 10 + (p.c8 + h.c9) % 10⟩

private abbrev SmallTen (p : Ten) : Prop :=
  p.c0 ≤ 9 ∧ p.c1 ≤ 9 ∧ p.c2 ≤ 9 ∧ p.c3 ≤ 9 ∧ p.c4 ≤ 9 ∧ p.c5 ≤ 9 ∧ p.c6 ≤ 9 ∧ p.c7 ≤ 9 ∧ p.c8 ≤ 9 ∧ p.c9 ≤ 9

private abbrev IncomingSupport (x y z : Nat) : Prop :=
  (x = 6 → y = 7 → 3 ≤ z) ∧
  (x = 7 → y = 5 → z ≤ 9) ∧
  (x = 10 → y = 10 → z ≤ 11) ∧
  (x = 11 → y = 9 → z ≤ 9) ∧
  (x = 9 → y = 9 → z ≤ 11) ∧
  (x = 10 → y = 17 → z ≤ 1 ∨ z = 9)

private abbrev FutureSupport (x y z : Nat) : Prop :=
  (x = 6 → y = 7 → z ≤ 1) ∧
  (x = 7 → y = 5 → 15 ≤ z) ∧
  (x = 10 → y = 10 → 14 ≤ z) ∧
  (x = 11 → y = 9 → 10 ≤ z) ∧
  (x = 9 → y = 9 → z = 9 ∨ 14 ≤ z) ∧
  (x = 10 → y = 17 → 2 ≤ z)

private def incomingTest (x y z : Nat) : Bool :=
  (!decide (x = 6) || (!decide (y = 7) || decide (3 ≤ z))) &&
  (!decide (x = 7) || (!decide (y = 5) || decide (z ≤ 9))) &&
  (!decide (x = 10) || (!decide (y = 10) || decide (z ≤ 11))) &&
  (!decide (x = 11) || (!decide (y = 9) || decide (z ≤ 9))) &&
  (!decide (x = 9) || (!decide (y = 9) || decide (z ≤ 11))) &&
  (!decide (x = 10) || (!decide (y = 17) || (decide (z ≤ 1) || decide (z = 9))))

private def futureTest (x y z : Nat) : Bool :=
  (!decide (x = 6) || (!decide (y = 7) || decide (z ≤ 1))) &&
  (!decide (x = 7) || (!decide (y = 5) || decide (15 ≤ z))) &&
  (!decide (x = 10) || (!decide (y = 10) || decide (14 ≤ z))) &&
  (!decide (x = 11) || (!decide (y = 9) || decide (10 ≤ z))) &&
  (!decide (x = 9) || (!decide (y = 9) || (decide (z = 9) || decide (14 ≤ z)))) &&
  (!decide (x = 10) || (!decide (y = 17) || decide (2 ≤ z)))

private def smallTenTest (p : Ten) : Bool :=
  decide (p.c0 ≤ 9) && decide (p.c1 ≤ 9) && decide (p.c2 ≤ 9) && decide (p.c3 ≤ 9) && decide (p.c4 ≤ 9) && decide (p.c5 ≤ 9) && decide (p.c6 ≤ 9) && decide (p.c7 ≤ 9) && decide (p.c8 ≤ 9) && decide (p.c9 ≤ 9)

private theorem smallTenTest_iff (p : Ten) :
    smallTenTest p = true ↔ SmallTen p := by
  simp only [smallTenTest, SmallTen, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem incomingTest_iff (x y z : Nat) :
    incomingTest x y z = true ↔ IncomingSupport x y z := by
  simp only [incomingTest, IncomingSupport, Bool.and_eq_true, Bool.or_eq_true,
    not_decide_eq_true, decide_eq_true_eq, Decidable.imp_iff_not_or, and_assoc, or_assoc]

private theorem futureTest_iff (x y z : Nat) :
    futureTest x y z = true ↔ FutureSupport x y z := by
  simp only [futureTest, FutureSupport, Bool.and_eq_true, Bool.or_eq_true,
    not_decide_eq_true, decide_eq_true_eq, Decidable.imp_iff_not_or, and_assoc, or_assoc]

private def incomingModel (x a8 a9 a b : Nat) : Ten :=
  gTen (gTen (grandSeed x a8 a9) a) b

private def incomingCheck (x a8 a9 a b : Nat) : Bool :=
  let u := incomingModel x a8 a9 a b
  incomingTest x u.c8 u.c9

private def futureModel (x y z a b c d e f : Nat) : Ten :=
  let q := ngTen (ngTen (ngTen (seedTen x y z) a) b) c
  ngTen (ngTen (gTen q d) e) f

private def futureCheck (x y z : Nat) (p : Ten) : Bool :=
  !smallTenTest p || futureTest x y z

private theorem futureCheck_sound (x y z : Nat) (p : Ten)
    (h : futureCheck x y z p = true) (hs : SmallTen p) :
    FutureSupport x y z := by
  have hb : smallTenTest p = true := (smallTenTest_iff p).mpr hs
  apply (futureTest_iff x y z).mp
  simpa only [futureCheck, hb, Bool.not_true, Bool.false_or] using h

private theorem incoming_row_6_0 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 0 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_1 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 1 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_2 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 2 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_3 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 3 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_4 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 4 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_5 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 5 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_6 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 6 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_7 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 7 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_8 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 8 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_9 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 9 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_10 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 10 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_11 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 11 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_12 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 12 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_13 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 13 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_14 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 14 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_15 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 15 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_16 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 16 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_17 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 17 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_6_18 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 18 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_incoming_6 :
    ∀ (a8 a9 : Fin 19) (a b : Fin 2),
      incomingCheck 6 a8.val a9.val a.val b.val = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 0) a9.val a.val b.val = true)
    incoming_row_6_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 1) a9.val a.val b.val = true)
    incoming_row_6_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 2) a9.val a.val b.val = true)
    incoming_row_6_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 3) a9.val a.val b.val = true)
    incoming_row_6_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 4) a9.val a.val b.val = true)
    incoming_row_6_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 5) a9.val a.val b.val = true)
    incoming_row_6_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 6) a9.val a.val b.val = true)
    incoming_row_6_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 7) a9.val a.val b.val = true)
    incoming_row_6_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 8) a9.val a.val b.val = true)
    incoming_row_6_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 9) a9.val a.val b.val = true)
    incoming_row_6_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 10) a9.val a.val b.val = true)
    incoming_row_6_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 11) a9.val a.val b.val = true)
    incoming_row_6_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 12) a9.val a.val b.val = true)
    incoming_row_6_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 13) a9.val a.val b.val = true)
    incoming_row_6_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 14) a9.val a.val b.val = true)
    incoming_row_6_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 15) a9.val a.val b.val = true)
    incoming_row_6_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 16) a9.val a.val b.val = true)
    incoming_row_6_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 17) a9.val a.val b.val = true)
    incoming_row_6_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 6 (i.val + 18) a9.val a.val b.val = true)
    incoming_row_6_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem incoming_row_7_0 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 0 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_1 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 1 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_2 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 2 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_3 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 3 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_4 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 4 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_5 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 5 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_6 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 6 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_7 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 7 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_8 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 8 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_9 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 9 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_10 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 10 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_11 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 11 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_12 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 12 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_13 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 13 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_14 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 14 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_15 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 15 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_16 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 16 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_17 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 17 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_7_18 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 18 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_incoming_7 :
    ∀ (a8 a9 : Fin 19) (a b : Fin 2),
      incomingCheck 7 a8.val a9.val a.val b.val = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 0) a9.val a.val b.val = true)
    incoming_row_7_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 1) a9.val a.val b.val = true)
    incoming_row_7_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 2) a9.val a.val b.val = true)
    incoming_row_7_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 3) a9.val a.val b.val = true)
    incoming_row_7_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 4) a9.val a.val b.val = true)
    incoming_row_7_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 5) a9.val a.val b.val = true)
    incoming_row_7_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 6) a9.val a.val b.val = true)
    incoming_row_7_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 7) a9.val a.val b.val = true)
    incoming_row_7_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 8) a9.val a.val b.val = true)
    incoming_row_7_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 9) a9.val a.val b.val = true)
    incoming_row_7_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 10) a9.val a.val b.val = true)
    incoming_row_7_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 11) a9.val a.val b.val = true)
    incoming_row_7_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 12) a9.val a.val b.val = true)
    incoming_row_7_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 13) a9.val a.val b.val = true)
    incoming_row_7_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 14) a9.val a.val b.val = true)
    incoming_row_7_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 15) a9.val a.val b.val = true)
    incoming_row_7_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 16) a9.val a.val b.val = true)
    incoming_row_7_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 17) a9.val a.val b.val = true)
    incoming_row_7_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 7 (i.val + 18) a9.val a.val b.val = true)
    incoming_row_7_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem incoming_row_9_0 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 0 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_1 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 1 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_2 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 2 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_3 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 3 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_4 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 4 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_5 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 5 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_6 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 6 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_7 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 7 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_8 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 8 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_9 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 9 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_10 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 10 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_11 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 11 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_12 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 12 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_13 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 13 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_14 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 14 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_15 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 15 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_16 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 16 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_17 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 17 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_9_18 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 18 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_incoming_9 :
    ∀ (a8 a9 : Fin 19) (a b : Fin 2),
      incomingCheck 9 a8.val a9.val a.val b.val = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 0) a9.val a.val b.val = true)
    incoming_row_9_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 1) a9.val a.val b.val = true)
    incoming_row_9_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 2) a9.val a.val b.val = true)
    incoming_row_9_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 3) a9.val a.val b.val = true)
    incoming_row_9_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 4) a9.val a.val b.val = true)
    incoming_row_9_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 5) a9.val a.val b.val = true)
    incoming_row_9_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 6) a9.val a.val b.val = true)
    incoming_row_9_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 7) a9.val a.val b.val = true)
    incoming_row_9_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 8) a9.val a.val b.val = true)
    incoming_row_9_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 9) a9.val a.val b.val = true)
    incoming_row_9_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 10) a9.val a.val b.val = true)
    incoming_row_9_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 11) a9.val a.val b.val = true)
    incoming_row_9_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 12) a9.val a.val b.val = true)
    incoming_row_9_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 13) a9.val a.val b.val = true)
    incoming_row_9_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 14) a9.val a.val b.val = true)
    incoming_row_9_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 15) a9.val a.val b.val = true)
    incoming_row_9_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 16) a9.val a.val b.val = true)
    incoming_row_9_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 17) a9.val a.val b.val = true)
    incoming_row_9_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 9 (i.val + 18) a9.val a.val b.val = true)
    incoming_row_9_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem incoming_row_10_0 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 0 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_1 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 1 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_2 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 2 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_3 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 3 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_4 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 4 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_5 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 5 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_6 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 6 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_7 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 7 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_8 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 8 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_9 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 9 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_10 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 10 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_11 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 11 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_12 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 12 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_13 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 13 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_14 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 14 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_15 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 15 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_16 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 16 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_17 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 17 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_10_18 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 18 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_incoming_10 :
    ∀ (a8 a9 : Fin 19) (a b : Fin 2),
      incomingCheck 10 a8.val a9.val a.val b.val = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 0) a9.val a.val b.val = true)
    incoming_row_10_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 1) a9.val a.val b.val = true)
    incoming_row_10_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 2) a9.val a.val b.val = true)
    incoming_row_10_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 3) a9.val a.val b.val = true)
    incoming_row_10_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 4) a9.val a.val b.val = true)
    incoming_row_10_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 5) a9.val a.val b.val = true)
    incoming_row_10_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 6) a9.val a.val b.val = true)
    incoming_row_10_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 7) a9.val a.val b.val = true)
    incoming_row_10_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 8) a9.val a.val b.val = true)
    incoming_row_10_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 9) a9.val a.val b.val = true)
    incoming_row_10_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 10) a9.val a.val b.val = true)
    incoming_row_10_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 11) a9.val a.val b.val = true)
    incoming_row_10_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 12) a9.val a.val b.val = true)
    incoming_row_10_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 13) a9.val a.val b.val = true)
    incoming_row_10_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 14) a9.val a.val b.val = true)
    incoming_row_10_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 15) a9.val a.val b.val = true)
    incoming_row_10_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 16) a9.val a.val b.val = true)
    incoming_row_10_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 17) a9.val a.val b.val = true)
    incoming_row_10_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 10 (i.val + 18) a9.val a.val b.val = true)
    incoming_row_10_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem incoming_row_11_0 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 0 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_1 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 1 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_2 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 2 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_3 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 3 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_4 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 4 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_5 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 5 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_6 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 6 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_7 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 7 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_8 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 8 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_9 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 9 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_10 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 10 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_11 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 11 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_12 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 12 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_13 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 13 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_14 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 14 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_15 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 15 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_16 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 16 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_17 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 17 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem incoming_row_11_18 :
    ∀ (a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 18 a9.val a.val b.val = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_incoming_11 :
    ∀ (a8 a9 : Fin 19) (a b : Fin 2),
      incomingCheck 11 a8.val a9.val a.val b.val = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 0) a9.val a.val b.val = true)
    incoming_row_11_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 1) a9.val a.val b.val = true)
    incoming_row_11_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 2) a9.val a.val b.val = true)
    incoming_row_11_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 3) a9.val a.val b.val = true)
    incoming_row_11_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 4) a9.val a.val b.val = true)
    incoming_row_11_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 5) a9.val a.val b.val = true)
    incoming_row_11_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 6) a9.val a.val b.val = true)
    incoming_row_11_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 7) a9.val a.val b.val = true)
    incoming_row_11_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 8) a9.val a.val b.val = true)
    incoming_row_11_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 9) a9.val a.val b.val = true)
    incoming_row_11_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 10) a9.val a.val b.val = true)
    incoming_row_11_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 11) a9.val a.val b.val = true)
    incoming_row_11_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 12) a9.val a.val b.val = true)
    incoming_row_11_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 13) a9.val a.val b.val = true)
    incoming_row_11_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 14) a9.val a.val b.val = true)
    incoming_row_11_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 15) a9.val a.val b.val = true)
    incoming_row_11_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 16) a9.val a.val b.val = true)
    incoming_row_11_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 17) a9.val a.val b.val = true)
    incoming_row_11_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a9 : Fin 19) (a b : Fin 2), incomingCheck 11 (i.val + 18) a9.val a.val b.val = true)
    incoming_row_11_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem finite_incoming (x : Nat)
    (hx : x = 4 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11)
    (a8 a9 : Fin 19) (a b : Fin 2) :
    IncomingSupport x (incomingModel x a8.val a9.val a.val b.val).c8
      (incomingModel x a8.val a9.val a.val b.val).c9 := by
  apply (incomingTest_iff x _ _).mp
  change incomingCheck x a8.val a9.val a.val b.val = true
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact finite_incoming_6 a8 a9 a b
  · exact finite_incoming_7 a8 a9 a b
  · rfl
  · exact finite_incoming_9 a8 a9 a b
  · exact finite_incoming_10 a8 a9 a b
  · exact finite_incoming_11 a8 a9 a b

private theorem future_row_6_7_0 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 0 (futureModel 6 7 0 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_1 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 1 (futureModel 6 7 1 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_2 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 2 (futureModel 6 7 2 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_3 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 3 (futureModel 6 7 3 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_4 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 4 (futureModel 6 7 4 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_5 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 5 (futureModel 6 7 5 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_6 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 6 (futureModel 6 7 6 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_7 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 7 (futureModel 6 7 7 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_8 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 8 (futureModel 6 7 8 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_9 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 9 (futureModel 6 7 9 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_10 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 10 (futureModel 6 7 10 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_11 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 11 (futureModel 6 7 11 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_12 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 12 (futureModel 6 7 12 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_13 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 13 (futureModel 6 7 13 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_14 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 14 (futureModel 6 7 14 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_15 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 15 (futureModel 6 7 15 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_16 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 16 (futureModel 6 7 16 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_17 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 17 (futureModel 6 7 17 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_6_7_18 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 6 7 18 (futureModel 6 7 18 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_future_6_7 :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      futureCheck 6 7 z.val (futureModel 6 7 z.val a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 0) (futureModel 6 7 (i.val + 0) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 1) (futureModel 6 7 (i.val + 1) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 2) (futureModel 6 7 (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 3) (futureModel 6 7 (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 4) (futureModel 6 7 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 5) (futureModel 6 7 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 6) (futureModel 6 7 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 7) (futureModel 6 7 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 8) (futureModel 6 7 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 9) (futureModel 6 7 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 10) (futureModel 6 7 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 11) (futureModel 6 7 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 12) (futureModel 6 7 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 13) (futureModel 6 7 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 14) (futureModel 6 7 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 15) (futureModel 6 7 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 16) (futureModel 6 7 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 17) (futureModel 6 7 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2), futureCheck 6 7 (i.val + 18) (futureModel 6 7 (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    future_row_6_7_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem future_row_7_5_0 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 0 (futureModel 7 5 0 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_1 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 1 (futureModel 7 5 1 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_2 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 2 (futureModel 7 5 2 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_3 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 3 (futureModel 7 5 3 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_4 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 4 (futureModel 7 5 4 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_5 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 5 (futureModel 7 5 5 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_6 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 6 (futureModel 7 5 6 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_7 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 7 (futureModel 7 5 7 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_8 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 8 (futureModel 7 5 8 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_9 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 9 (futureModel 7 5 9 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_10 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 10 (futureModel 7 5 10 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_11 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 11 (futureModel 7 5 11 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_12 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 12 (futureModel 7 5 12 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_13 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 13 (futureModel 7 5 13 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_14 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 14 (futureModel 7 5 14 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_15 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 15 (futureModel 7 5 15 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_16 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 16 (futureModel 7 5 16 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_17 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 17 (futureModel 7 5 17 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_7_5_18 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 7 5 18 (futureModel 7 5 18 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_future_7_5 :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      futureCheck 7 5 z.val (futureModel 7 5 z.val a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 0) (futureModel 7 5 (i.val + 0) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 1) (futureModel 7 5 (i.val + 1) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 2) (futureModel 7 5 (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 3) (futureModel 7 5 (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 4) (futureModel 7 5 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 5) (futureModel 7 5 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 6) (futureModel 7 5 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 7) (futureModel 7 5 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 8) (futureModel 7 5 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 9) (futureModel 7 5 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 10) (futureModel 7 5 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 11) (futureModel 7 5 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 12) (futureModel 7 5 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 13) (futureModel 7 5 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 14) (futureModel 7 5 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 15) (futureModel 7 5 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 16) (futureModel 7 5 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 17) (futureModel 7 5 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2), futureCheck 7 5 (i.val + 18) (futureModel 7 5 (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    future_row_7_5_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem future_row_10_10_0 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 0 (futureModel 10 10 0 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_1 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 1 (futureModel 10 10 1 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_2 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 2 (futureModel 10 10 2 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_3 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 3 (futureModel 10 10 3 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_4 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 4 (futureModel 10 10 4 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_5 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 5 (futureModel 10 10 5 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_6 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 6 (futureModel 10 10 6 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_7 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 7 (futureModel 10 10 7 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_8 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 8 (futureModel 10 10 8 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_9 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 9 (futureModel 10 10 9 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_10 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 10 (futureModel 10 10 10 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_11 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 11 (futureModel 10 10 11 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_12 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 12 (futureModel 10 10 12 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_13 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 13 (futureModel 10 10 13 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_14 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 14 (futureModel 10 10 14 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_15 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 15 (futureModel 10 10 15 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_16 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 16 (futureModel 10 10 16 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_17 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 17 (futureModel 10 10 17 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_10_18 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 10 18 (futureModel 10 10 18 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_future_10_10 :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      futureCheck 10 10 z.val (futureModel 10 10 z.val a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 0) (futureModel 10 10 (i.val + 0) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 1) (futureModel 10 10 (i.val + 1) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 2) (futureModel 10 10 (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 3) (futureModel 10 10 (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 4) (futureModel 10 10 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 5) (futureModel 10 10 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 6) (futureModel 10 10 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 7) (futureModel 10 10 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 8) (futureModel 10 10 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 9) (futureModel 10 10 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 10) (futureModel 10 10 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 11) (futureModel 10 10 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 12) (futureModel 10 10 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 13) (futureModel 10 10 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 14) (futureModel 10 10 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 15) (futureModel 10 10 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 16) (futureModel 10 10 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 17) (futureModel 10 10 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2), futureCheck 10 10 (i.val + 18) (futureModel 10 10 (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_10_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem future_row_11_9_0 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 0 (futureModel 11 9 0 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_1 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 1 (futureModel 11 9 1 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_2 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 2 (futureModel 11 9 2 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_3 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 3 (futureModel 11 9 3 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_4 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 4 (futureModel 11 9 4 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_5 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 5 (futureModel 11 9 5 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_6 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 6 (futureModel 11 9 6 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_7 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 7 (futureModel 11 9 7 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_8 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 8 (futureModel 11 9 8 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_9 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 9 (futureModel 11 9 9 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_10 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 10 (futureModel 11 9 10 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_11 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 11 (futureModel 11 9 11 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_12 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 12 (futureModel 11 9 12 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_13 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 13 (futureModel 11 9 13 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_14 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 14 (futureModel 11 9 14 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_15 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 15 (futureModel 11 9 15 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_16 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 16 (futureModel 11 9 16 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_17 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 17 (futureModel 11 9 17 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_11_9_18 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 11 9 18 (futureModel 11 9 18 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_future_11_9 :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      futureCheck 11 9 z.val (futureModel 11 9 z.val a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 0) (futureModel 11 9 (i.val + 0) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 1) (futureModel 11 9 (i.val + 1) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 2) (futureModel 11 9 (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 3) (futureModel 11 9 (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 4) (futureModel 11 9 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 5) (futureModel 11 9 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 6) (futureModel 11 9 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 7) (futureModel 11 9 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 8) (futureModel 11 9 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 9) (futureModel 11 9 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 10) (futureModel 11 9 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 11) (futureModel 11 9 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 12) (futureModel 11 9 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 13) (futureModel 11 9 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 14) (futureModel 11 9 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 15) (futureModel 11 9 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 16) (futureModel 11 9 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 17) (futureModel 11 9 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2), futureCheck 11 9 (i.val + 18) (futureModel 11 9 (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    future_row_11_9_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem future_row_9_9_0 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 0 (futureModel 9 9 0 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_1 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 1 (futureModel 9 9 1 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_2 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 2 (futureModel 9 9 2 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_3 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 3 (futureModel 9 9 3 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_4 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 4 (futureModel 9 9 4 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_5 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 5 (futureModel 9 9 5 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_6 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 6 (futureModel 9 9 6 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_7 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 7 (futureModel 9 9 7 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_8 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 8 (futureModel 9 9 8 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_9 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 9 (futureModel 9 9 9 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_10 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 10 (futureModel 9 9 10 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_11 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 11 (futureModel 9 9 11 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_12 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 12 (futureModel 9 9 12 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_13 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 13 (futureModel 9 9 13 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_14 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 14 (futureModel 9 9 14 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_15 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 15 (futureModel 9 9 15 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_16 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 16 (futureModel 9 9 16 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_17 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 17 (futureModel 9 9 17 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_9_9_18 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 9 9 18 (futureModel 9 9 18 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_future_9_9 :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      futureCheck 9 9 z.val (futureModel 9 9 z.val a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 0) (futureModel 9 9 (i.val + 0) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 1) (futureModel 9 9 (i.val + 1) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 2) (futureModel 9 9 (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 3) (futureModel 9 9 (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 4) (futureModel 9 9 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 5) (futureModel 9 9 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 6) (futureModel 9 9 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 7) (futureModel 9 9 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 8) (futureModel 9 9 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 9) (futureModel 9 9 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 10) (futureModel 9 9 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 11) (futureModel 9 9 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 12) (futureModel 9 9 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 13) (futureModel 9 9 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 14) (futureModel 9 9 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 15) (futureModel 9 9 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 16) (futureModel 9 9 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 17) (futureModel 9 9 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2), futureCheck 9 9 (i.val + 18) (futureModel 9 9 (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    future_row_9_9_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem future_row_10_17_0 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 0 (futureModel 10 17 0 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_1 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 1 (futureModel 10 17 1 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_2 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 2 (futureModel 10 17 2 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_3 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 3 (futureModel 10 17 3 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_4 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 4 (futureModel 10 17 4 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_5 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 5 (futureModel 10 17 5 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_6 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 6 (futureModel 10 17 6 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_7 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 7 (futureModel 10 17 7 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_8 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 8 (futureModel 10 17 8 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_9 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 9 (futureModel 10 17 9 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_10 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 10 (futureModel 10 17 10 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_11 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 11 (futureModel 10 17 11 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_12 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 12 (futureModel 10 17 12 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_13 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 13 (futureModel 10 17 13 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_14 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 14 (futureModel 10 17 14 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_15 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 15 (futureModel 10 17 15 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_16 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 16 (futureModel 10 17 16 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_17 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 17 (futureModel 10 17 17 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem future_row_10_17_18 :
    ∀ (a b c d e f : Fin 2),
      futureCheck 10 17 18 (futureModel 10 17 18 a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_future_10_17 :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      futureCheck 10 17 z.val (futureModel 10 17 z.val a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 0) (futureModel 10 17 (i.val + 0) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 1) (futureModel 10 17 (i.val + 1) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 2) (futureModel 10 17 (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 3) (futureModel 10 17 (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 4) (futureModel 10 17 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 5) (futureModel 10 17 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 6) (futureModel 10 17 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 7) (futureModel 10 17 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 8) (futureModel 10 17 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 9) (futureModel 10 17 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 10) (futureModel 10 17 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 11) (futureModel 10 17 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 12) (futureModel 10 17 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 13) (futureModel 10 17 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 14) (futureModel 10 17 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 15) (futureModel 10 17 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 16) (futureModel 10 17 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 17) (futureModel 10 17 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2), futureCheck 10 17 (i.val + 18) (futureModel 10 17 (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    future_row_10_17_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem finite_future (x y : Nat) (z : Fin 19)
    (a b c d e f : Fin 2)
    (hs : SmallTen (futureModel x y z.val a.val b.val c.val d.val e.val f.val)) :
    FutureSupport x y z.val := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hx hy
    subst x
    subst y
    have h := futureCheck_sound 6 7 z.val _
      (finite_future_6_7 z a b c d e f) hs
    exact h.1 rfl rfl
  · intro hx hy
    subst x
    subst y
    have h := futureCheck_sound 7 5 z.val _
      (finite_future_7_5 z a b c d e f) hs
    exact h.2.1 rfl rfl
  · intro hx hy
    subst x
    subst y
    have h := futureCheck_sound 10 10 z.val _
      (finite_future_10_10 z a b c d e f) hs
    exact h.2.2.1 rfl rfl
  · intro hx hy
    subst x
    subst y
    have h := futureCheck_sound 11 9 z.val _
      (finite_future_11_9 z a b c d e f) hs
    exact h.2.2.2.1 rfl rfl
  · intro hx hy
    subst x
    subst y
    have h := futureCheck_sound 9 9 z.val _
      (finite_future_9_9 z a b c d e f) hs
    exact h.2.2.2.2.1 rfl rfl
  · intro hx hy
    subst x
    subst y
    have h := futureCheck_sound 10 17 z.val _
      (finite_future_10_17 z a b c d e f) hs
    exact h.2.2.2.2.2 rfl rfl

private theorem lowTen_actual (q : Nat → Nat) :
    lowTen (readTen q) =
      ⟨carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9⟩ := by
  rfl

private theorem highTen_actual (q : Nat → Nat) (L : Nat)
    (hL : 10 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i)) :
    highTen (readTen q) (carry q (L - 10)) =
      ⟨carry q L, carry q (L - 1), carry q (L - 2), carry q (L - 3), carry q (L - 4), carry q (L - 5), carry q (L - 6), carry q (L - 7), carry q (L - 8), carry q (L - 9)⟩ := by
  have h0 : carry q L =
      (q 0 + carry q (L - 1)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 10) hL) hs).2
  have h1 : carry q (L - 1) =
      (q 1 + carry q (L - 2)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 10) hL) hs).2
  have h2 : carry q (L - 2) =
      (q 2 + carry q (L - 3)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 10) hL) hs).2
  have h3 : carry q (L - 3) =
      (q 3 + carry q (L - 4)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 10) hL) hs).2
  have h4 : carry q (L - 4) =
      (q 4 + carry q (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 10) hL) hs).2
  have h5 : carry q (L - 5) =
      (q 5 + carry q (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 10) hL) hs).2
  have h6 : carry q (L - 6) =
      (q 6 + carry q (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 6
        (Nat.lt_of_lt_of_le (by decide : 6 < 10) hL) hs).2
  have h7 : carry q (L - 7) =
      (q 7 + carry q (L - 8)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 7
        (Nat.lt_of_lt_of_le (by decide : 7 < 10) hL) hs).2
  have h8 : carry q (L - 8) =
      (q 8 + carry q (L - 9)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 8
        (Nat.lt_of_lt_of_le (by decide : 8 < 10) hL) hs).2
  have h9 : carry q (L - 9) =
      (q 9 + carry q (L - 10)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 9
        (Nat.lt_of_lt_of_le (by decide : 9 < 10) hL) hs).2
  apply ten_ext <;> simp only [highTen, readTen, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem ngTen_actual (q : Nat → Nat) (L : Nat)
    (hL : 10 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 0) :
    readTen (nextColumns q L) = ngTen (readTen q) (carry q (L - 10)) := by
  have hl := lowTen_actual q
  have hh := highTen_actual q L hL hs
  apply ten_ext
  · change nextColumns q L 0 =
      (q 0 + (lowTen (readTen q)).c0) % 10 +
      (q 0 + (highTen (readTen q) (carry q (L - 10))).c1) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 10) hL) hs hc
  · change nextColumns q L 1 =
      (q 1 + (lowTen (readTen q)).c1) % 10 +
      (q 1 + (highTen (readTen q) (carry q (L - 10))).c2) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 10) hL) hs hc
  · change nextColumns q L 2 =
      (q 2 + (lowTen (readTen q)).c2) % 10 +
      (q 2 + (highTen (readTen q) (carry q (L - 10))).c3) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 10) hL) hs hc
  · change nextColumns q L 3 =
      (q 3 + (lowTen (readTen q)).c3) % 10 +
      (q 3 + (highTen (readTen q) (carry q (L - 10))).c4) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 10) hL) hs hc
  · change nextColumns q L 4 =
      (q 4 + (lowTen (readTen q)).c4) % 10 +
      (q 4 + (highTen (readTen q) (carry q (L - 10))).c5) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 10) hL) hs hc
  · change nextColumns q L 5 =
      (q 5 + (lowTen (readTen q)).c5) % 10 +
      (q 5 + (highTen (readTen q) (carry q (L - 10))).c6) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 10) hL) hs hc
  · change nextColumns q L 6 =
      (q 6 + (lowTen (readTen q)).c6) % 10 +
      (q 6 + (highTen (readTen q) (carry q (L - 10))).c7) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 6
        (Nat.lt_of_lt_of_le (by decide : 6 < 10) hL) hs hc
  · change nextColumns q L 7 =
      (q 7 + (lowTen (readTen q)).c7) % 10 +
      (q 7 + (highTen (readTen q) (carry q (L - 10))).c8) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 7
        (Nat.lt_of_lt_of_le (by decide : 7 < 10) hL) hs hc
  · change nextColumns q L 8 =
      (q 8 + (lowTen (readTen q)).c8) % 10 +
      (q 8 + (highTen (readTen q) (carry q (L - 10))).c9) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 8
        (Nat.lt_of_lt_of_le (by decide : 8 < 10) hL) hs hc
  · change nextColumns q L 9 =
      (q 9 + (lowTen (readTen q)).c9) % 10 +
      (q 9 + carry q (L - 10)) % 10
    rw [hl]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 9
        (Nat.lt_of_lt_of_le (by decide : 9 < 10) hL) hs hc

private theorem gTen_actual (q : Nat → Nat) (L : Nat)
    (hL : 10 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 1) :
    readTen (nextColumns q L) = gTen (readTen q) (carry q (L - 10)) := by
  have hl := lowTen_actual q
  have hh := highTen_actual q L hL hs
  apply ten_ext
  · change nextColumns q L 0 = (q 0 + (lowTen (readTen q)).c0) % 10 + 1
    rw [hl]
    simpa only [Nat.sub_zero, extended, Nat.lt_irrefl, if_false, hc] using
      folded_emission_overflow q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 10) hL) hc
  · change nextColumns q L 1 =
      (q 1 + (lowTen (readTen q)).c1) % 10 +
      (q 0 + (highTen (readTen q) (carry q (L - 10))).c1) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 0
      (Nat.lt_of_lt_of_le (by decide : 0 < 10) hL) hs
    have he := folded_emission_overflow q L 1
      (Nat.lt_of_lt_of_le (by decide : 1 < 10) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 2 =
      (q 2 + (lowTen (readTen q)).c2) % 10 +
      (q 1 + (highTen (readTen q) (carry q (L - 10))).c2) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 1
      (Nat.lt_of_lt_of_le (by decide : 1 < 10) hL) hs
    have he := folded_emission_overflow q L 2
      (Nat.lt_of_lt_of_le (by decide : 2 < 10) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 3 =
      (q 3 + (lowTen (readTen q)).c3) % 10 +
      (q 2 + (highTen (readTen q) (carry q (L - 10))).c3) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 2
      (Nat.lt_of_lt_of_le (by decide : 2 < 10) hL) hs
    have he := folded_emission_overflow q L 3
      (Nat.lt_of_lt_of_le (by decide : 3 < 10) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 4 =
      (q 4 + (lowTen (readTen q)).c4) % 10 +
      (q 3 + (highTen (readTen q) (carry q (L - 10))).c4) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 3
      (Nat.lt_of_lt_of_le (by decide : 3 < 10) hL) hs
    have he := folded_emission_overflow q L 4
      (Nat.lt_of_lt_of_le (by decide : 4 < 10) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 5 =
      (q 5 + (lowTen (readTen q)).c5) % 10 +
      (q 4 + (highTen (readTen q) (carry q (L - 10))).c5) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 4
      (Nat.lt_of_lt_of_le (by decide : 4 < 10) hL) hs
    have he := folded_emission_overflow q L 5
      (Nat.lt_of_lt_of_le (by decide : 5 < 10) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 6 =
      (q 6 + (lowTen (readTen q)).c6) % 10 +
      (q 5 + (highTen (readTen q) (carry q (L - 10))).c6) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 5
      (Nat.lt_of_lt_of_le (by decide : 5 < 10) hL) hs
    have he := folded_emission_overflow q L 6
      (Nat.lt_of_lt_of_le (by decide : 6 < 10) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 7 =
      (q 7 + (lowTen (readTen q)).c7) % 10 +
      (q 6 + (highTen (readTen q) (carry q (L - 10))).c7) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 6
      (Nat.lt_of_lt_of_le (by decide : 6 < 10) hL) hs
    have he := folded_emission_overflow q L 7
      (Nat.lt_of_lt_of_le (by decide : 7 < 10) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 8 =
      (q 8 + (lowTen (readTen q)).c8) % 10 +
      (q 7 + (highTen (readTen q) (carry q (L - 10))).c8) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 7
      (Nat.lt_of_lt_of_le (by decide : 7 < 10) hL) hs
    have he := folded_emission_overflow q L 8
      (Nat.lt_of_lt_of_le (by decide : 8 < 10) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 9 =
      (q 9 + (lowTen (readTen q)).c9) % 10 +
      (q 8 + (highTen (readTen q) (carry q (L - 10))).c9) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 8
      (Nat.lt_of_lt_of_le (by decide : 8 < 10) hL) hs
    have he := folded_emission_overflow q L 9
      (Nat.lt_of_lt_of_le (by decide : 9 < 10) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he

private theorem next_coordinate_bounds (x k : Nat)
    (h : EightNextCases x k) :
    4 ≤ x ∧ x ≤ 11 ∧ (x = 4 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11) := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hx, _⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · rcases hx with rfl | rfl <;> decide

private theorem first_eight_coordinates (q : Nat → Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] =
      [a0, a1, a2, a3, a4, a5, a6, a7]) :
    q 0 = a0 ∧ q 1 = a1 ∧ q 2 = a2 ∧ q 3 = a3 ∧
      q 4 = a4 ∧ q 5 = a5 ∧ q 6 = a6 ∧ q 7 = a7 := by
  obtain ⟨h0, h⟩ := List.cons.inj h
  obtain ⟨h1, h⟩ := List.cons.inj h
  obtain ⟨h2, h⟩ := List.cons.inj h
  obtain ⟨h3, h⟩ := List.cons.inj h
  obtain ⟨h4, h⟩ := List.cons.inj h
  obtain ⟨h5, h⟩ := List.cons.inj h
  obtain ⟨h6, h⟩ := List.cons.inj h
  obtain ⟨h7, _⟩ := List.cons.inj h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- The width is forced by symmetry of the SAME grandpredecessor. -/
private theorem grand_width_fifteen (A : Nat → Nat) (V x : Nat)
    (hA : Admissible V A) (hV : 8 ≤ V) (hx : 4 ≤ x)
    (hA1 : A 1 = 16) (hA2 : A 2 = 11) (hA4 : A 4 = 7)
    (hA5 : A 5 = 2) (hA6 : A 6 = 9) (hA7 : A 7 = x + 7) :
    15 ≤ V := by
  by_cases hV15 : 15 ≤ V
  · exact hV15
  · have hCases : V = 8 ∨ V = 9 ∨ V = 10 ∨ V = 11 ∨
        V = 12 ∨ V = 13 ∨ V = 14 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hs : A 1 = A 6 := hA.2.2.2.1 1 (by decide)
      rw [hA1, hA6] at hs
      omega
    · have hs : A 2 = A 6 := hA.2.2.2.1 2 (by decide)
      rw [hA2, hA6] at hs
      omega
    · have hs : A 4 = A 5 := hA.2.2.2.1 4 (by decide)
      rw [hA4, hA5] at hs
      omega
    · have hs : A 4 = A 6 := hA.2.2.2.1 4 (by decide)
      rw [hA4, hA6] at hs
      omega
    · have hs : A 5 = A 6 := hA.2.2.2.1 5 (by decide)
      rw [hA5, hA6] at hs
      omega
    · have hs : A 5 = A 7 := hA.2.2.2.1 5 (by decide)
      rw [hA5, hA7] at hs
      omega
    · have hs : A 6 = A 7 := hA.2.2.2.1 6 (by decide)
      rw [hA6, hA7] at hs
      omega

/-- Both ten-coordinate growing joins use the actual SAME A and P. -/
private theorem physical_incoming
    (A P U : Nat → Nat) (V W x : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 15 ≤ V) (hWV : W = V + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hx : x = 4 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11)
    (hA0 : A 0 = 9) (hA1 : A 1 = 16) (hA2 : A 2 = 11)
    (hA3 : A 3 = 9) (hA4 : A 4 = 7) (hA5 : A 5 = 2)
    (hA6 : A 6 = 9) (hA7 : A 7 = x + 7)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) :
    IncomingSupport x (U 8) (U 9) := by
  have hVten : 10 ≤ V := Nat.le_trans (by decide : 10 ≤ 15) hV
  have hWten : 10 ≤ W := by omega
  let a8 : Fin 19 := ⟨A 8, Nat.lt_succ_of_le (hA.2.2.1 8 (by omega))⟩
  let a9 : Fin 19 := ⟨A 9, Nat.lt_succ_of_le (hA.2.2.1 9 (by omega))⟩
  let a : Fin 2 := ⟨carry A (V - 10), Nat.lt_succ_of_le
    (carry_bounded A V hA.2.2.1 (V - 10) (Nat.sub_le V 10))⟩
  let b : Fin 2 := ⟨carry P (W - 10), Nat.lt_succ_of_le
    (carry_bounded P W hP.2.2.1 (W - 10) (Nat.sub_le W 10))⟩
  have hseed : readTen A = grandSeed x a8.val a9.val := by
    apply ten_ext
    · exact hA0
    · exact hA1
    · exact hA2
    · exact hA3
    · exact hA4
    · exact hA5
    · exact hA6
    · exact hA7
    · rfl
    · rfl
  have hAPread : readTen (nextColumns A V) = readTen P :=
    readTen_congr _ _ (fun i hi => hAP i (by omega))
  have hPUread : readTen (nextColumns P W) = readTen U :=
    readTen_congr _ _ (fun i hi => hPU i (by omega))
  have hPread := gTen_actual A V hVten hA.2.2.2.1 hGrowA
  rw [hAPread, hseed] at hPread
  change readTen P = gTen (grandSeed x a8.val a9.val) a.val at hPread
  have hUread := gTen_actual P W hWten hP.2.2.2.1 hGrowP
  rw [hPUread, hPread] at hUread
  change readTen U = incomingModel x a8.val a9.val a.val b.val at hUread
  have h := finite_incoming x hx a8 a9 a b
  rw [← hUread] at h
  exact h

private theorem physical_future
    (U : Nat → Nat) (L x : Nat) (hU : Admissible L U) (hL : 10 ≤ L)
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
    (hUfive : U 5 = 8) (hUsix : U 6 = 3) (hUseven : U 7 = x)
    : FutureSupport x (U 8) (U 9) := by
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
  have hLg : 10 ≤ L + 1 := Nat.le_trans hL (Nat.le_succ L)
  let z : Fin 19 := ⟨U 9, Nat.lt_succ_of_le (hU.2.2.1 9 (by omega))⟩
  let a : Fin 2 := ⟨carry U (L - 10), Nat.lt_succ_of_le
    (carry_bounded U L hU.2.2.1 (L - 10) (Nat.sub_le L 10))⟩
  let b : Fin 2 := ⟨carry (T U L) (L - 10), Nat.lt_succ_of_le
    (carry_bounded (T U L) L hT.2.2.1 (L - 10) (Nat.sub_le L 10))⟩
  let c : Fin 2 := ⟨carry (R U L) (L - 10), Nat.lt_succ_of_le
    (carry_bounded (R U L) L hR.2.2.1 (L - 10) (Nat.sub_le L 10))⟩
  let d : Fin 2 := ⟨carry (Q U L) (L - 10), Nat.lt_succ_of_le
    (carry_bounded (Q U L) L hQad.2.2.1 (L - 10) (Nat.sub_le L 10))⟩
  let e : Fin 2 := ⟨carry B ((L + 1) - 10), Nat.lt_succ_of_le
    (carry_bounded B (L + 1) hB.2.2.1 ((L + 1) - 10)
      (Nat.sub_le (L + 1) 10))⟩
  let f : Fin 2 := ⟨carry C ((L + 1) - 10), Nat.lt_succ_of_le
    (carry_bounded C (L + 1) hC.2.2.1 ((L + 1) - 10)
      (Nat.sub_le (L + 1) 10))⟩
  have hseed : readTen U = seedTen x (U 8) z.val := by
    apply ten_ext
    · exact hUzero
    · exact hUone
    · exact hUtwo
    · exact hUthree
    · exact hUfour
    · exact hUfive
    · exact hUsix
    · exact hUseven
    · rfl
    · rfl
  have hTread := ngTen_actual U L hL hU.2.2.2.1 hcU
  change readTen (T U L) = ngTen (readTen U) a.val at hTread
  rw [hseed] at hTread
  have hRread := ngTen_actual (T U L) L hL hT.2.2.2.1 hcT
  change readTen (R U L) = ngTen (readTen (T U L)) b.val at hRread
  rw [hTread] at hRread
  have hQread := ngTen_actual (R U L) L hL hR.2.2.2.1 hcR
  change readTen (Q U L) = ngTen (readTen (R U L)) c.val at hQread
  rw [hRread] at hQread
  have hBread := gTen_actual (Q U L) L hL hQad.2.2.2.1 hg
  change readTen B = gTen (readTen (Q U L)) d.val at hBread
  rw [hQread] at hBread
  have hCread := ngTen_actual B (L + 1) hLg hB.2.2.2.1 h0
  change readTen C = ngTen (readTen B) e.val at hCread
  rw [hBread] at hCread
  have hDread := ngTen_actual C (L + 1) hLg hC.2.2.2.1 h1
  change readTen D = ngTen (readTen C) f.val at hDread
  rw [hCread] at hDread
  have hDsmall : SmallTen (readTen D) := by
    exact ⟨hsmall 0 (Nat.lt_of_lt_of_le (by decide : 0 < 10) hLg),
      hsmall 1 (Nat.lt_of_lt_of_le (by decide : 1 < 10) hLg),
      hsmall 2 (Nat.lt_of_lt_of_le (by decide : 2 < 10) hLg),
      hsmall 3 (Nat.lt_of_lt_of_le (by decide : 3 < 10) hLg),
      hsmall 4 (Nat.lt_of_lt_of_le (by decide : 4 < 10) hLg),
      hsmall 5 (Nat.lt_of_lt_of_le (by decide : 5 < 10) hLg),
      hsmall 6 (Nat.lt_of_lt_of_le (by decide : 6 < 10) hLg),
      hsmall 7 (Nat.lt_of_lt_of_le (by decide : 7 < 10) hLg),
      hsmall 8 (Nat.lt_of_lt_of_le (by decide : 8 < 10) hLg),
      hsmall 9 (Nat.lt_of_lt_of_le (by decide : 9 < 10) hLg)⟩
  rw [hDread] at hDsmall
  change SmallTen (futureModel x (U 8) z.val a.val b.val c.val d.val e.val f.val) at hDsmall
  exact finite_future x (U 8) z a b c d e f hDsmall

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

private theorem join_ninth_bounds (x y z : Nat)
    (hi : IncomingSupport x y z) (hf : FutureSupport x y z) :
    (x = 6 → y ≠ 7) ∧
    (x = 7 → y ≠ 5) ∧
    (x = 10 → y ≠ 10) ∧
    (x = 11 → y ≠ 9) ∧
    (x = 9 → y = 9 → z = 9) ∧
    (x = 10 → y = 17 → z = 9) := by
  obtain ⟨hi0, hi1, hi2, hi3, hi4, hi5⟩ := hi
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5⟩ := hf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hx hy
    have hlow := hi0 hx hy
    have hhigh := hf0 hx hy
    omega
  · intro hx hy
    have hlow := hi1 hx hy
    have hhigh := hf1 hx hy
    omega
  · intro hx hy
    have hlow := hi2 hx hy
    have hhigh := hf2 hx hy
    omega
  · intro hx hy
    have hlow := hi3 hx hy
    have hhigh := hf3 hx hy
    omega
  · intro hx hy
    have hlow := hi4 hx hy
    have hhigh := hf4 hx hy
    omega
  · intro hx hy
    have hlow := hi5 hx hy
    have hhigh := hf5 hx hy
    omega

/-- Four SAME-history pair exclusions and two forced ninth-column values. -/
theorem actual196_0001000_ten_eighth_ninth_compatibility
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
    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
      (columnSum d L 7 = 6 → columnSum d L 8 ≠ 7) ∧
      (columnSum d L 7 = 7 → columnSum d L 8 ≠ 5) ∧
      (columnSum d L 7 = 10 → columnSum d L 8 ≠ 10) ∧
      (columnSum d L 7 = 11 → columnSum d L 8 ≠ 9) ∧
      (columnSum d L 7 = 9 → columnSum d L 8 = 9 → columnSum d L 9 = 9) ∧
      (columnSum d L 7 = 10 → columnSum d L 8 = 17 → columnSum d L 9 = 9) := by
  intro hUfour hUfive
  have hContinuation :=
    OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  rcases hContinuation with hsmall | ⟨_hUfour, _hLeight, _hUsixBound, hCases⟩
  · exact False.elim ((by decide : ¬ (9 : Nat) ≤ 8)
      (by simpa only [hUfour] using hsmall))
  · rcases hCases with hEight | hNine
    ·
      obtain ⟨_hUfive, hUsix, _hAzero, _hBzero, _hCone, _hDone,
        _hQthree, _hQfour, _hQfive, _hQlarge, _hLten, hNextCases,
        a, p, V, W, ha, hp, hVeight, hWV, hLW, hGrowA, hGrowP,
        hAP, hPU, hGrand, hPred, _hPcut⟩ := hEight
      obtain ⟨hXlo, hXhi, hXcases⟩ :=
        next_coordinate_bounds _ _ hNextCases
      have hGrandAd : Admissible V (columnSum a V) :=
        NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
      have hPredAd : Admissible W (columnSum p W) :=
        NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
      obtain ⟨hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7⟩ :=
        first_eight_coordinates (columnSum a V) 9 16 11 9 7 2 9
          (columnSum d L 7 + 7) hGrand
      have hVfifteen : 15 ≤ V :=
        grand_width_fifteen (columnSum a V) V (columnSum d L 7)
          hGrandAd hVeight hXlo hA1 hA2 hA4 hA5 hA6 hA7
      have hLseventeen : 17 ≤ L := by omega
      have hIncoming := physical_incoming
        (columnSum a V) (columnSum p W) (columnSum d L) V W (columnSum d L 7)
        hGrandAd hPredAd hVfifteen hWV hGrowA hGrowP hXcases
        hA0 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hAP hPU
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
      have hFuture := physical_future
        (columnSum d L) L (columnSum d L 7) hU
        (Nat.le_trans (by decide : 10 ≤ 17) hLseventeen)
        hcU hcT hcR hg h0 h1 hsmall hUzero hUone hUtwo hUthree
        hUfour hUfive hUsix rfl
      exact join_ninth_bounds (columnSum d L 7) (columnSum d L 8)
        (columnSum d L 9) hIncoming hFuture
    · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
      exact False.elim ((by decide : (8 : Nat) ≠ 9) hcontr)

#print axioms actual196_0001000_ten_eighth_ninth_compatibility

end P196.Actual196NongrowthAdjacency.OuterElevenTenEighthNinthCompatibility
