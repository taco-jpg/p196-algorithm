import P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

/-! SOURCE_ONLY_UNCOMPILED.
Only the SAME original actual196 Ten branch U4=9,U5=8,U7=4,U8=9.
The accepted EightContinuation supplies the SAME growing A -> P -> U history.
This module derives P8=8, A8 in {6,15}, and 5<=P9<=16 from those actual edges.
The SAME P -> U edge also couples every surviving U9 value to P9 and its cut bit.
The original six future transitions and t+7 palindrome then constrain U9 and
Q9 jointly. No finite-prefix realization or new public premise is asserted.
The prior31 and Eight42 packets remain preserved, source-only, and unimported.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext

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

private def seedTen (x y z : Nat) : Ten := ⟨1, 7, 15, 10, 9, 8, 3, x, y, z⟩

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

private abbrev FourNineNext (z : Nat) (q : Ten) : Prop :=
  (q.c6 = 9 ∧ q.c7 = 9 ∧ q.c8 = 9 ∧
    (((z = 9 ∨ z = 14 ∨ z = 17) ∧ q.c9 = 9) ∨
     (z = 16 ∧ (q.c9 = 9 ∨ q.c9 = 10 ∨ q.c9 = 11 ∨ q.c9 = 14 ∨ q.c9 = 15 ∨ q.c9 = 16)))) ∨
  (q.c6 = 10 ∧ q.c7 = 0 ∧ q.c8 = 0 ∧
    (((z = 9 ∨ z = 14) ∧ q.c9 = 0) ∨
     (z = 17 ∧ (q.c9 = 0 ∨ q.c9 = 1 ∨ q.c9 = 2 ∨ q.c9 = 4)) ∨
     (z = 18 ∧ (q.c9 = 5 ∨ q.c9 = 6 ∨ q.c9 = 7 ∨ q.c9 = 9 ∨ q.c9 = 10 ∨ q.c9 = 11))))

private def fourNineTest (z : Nat) (q : Ten) : Bool :=
  (decide (q.c6 = 9) && decide (q.c7 = 9) && decide (q.c8 = 9) &&
    (((decide (z = 9) || decide (z = 14) || decide (z = 17)) && decide (q.c9 = 9)) ||
     (decide (z = 16) && (decide (q.c9 = 9) || decide (q.c9 = 10) || decide (q.c9 = 11) ||
       decide (q.c9 = 14) || decide (q.c9 = 15) || decide (q.c9 = 16))))) ||
  (decide (q.c6 = 10) && decide (q.c7 = 0) && decide (q.c8 = 0) &&
    (((decide (z = 9) || decide (z = 14)) && decide (q.c9 = 0)) ||
     (decide (z = 17) && (decide (q.c9 = 0) || decide (q.c9 = 1) || decide (q.c9 = 2) || decide (q.c9 = 4))) ||
     (decide (z = 18) && (decide (q.c9 = 5) || decide (q.c9 = 6) || decide (q.c9 = 7) ||
       decide (q.c9 = 9) || decide (q.c9 = 10) || decide (q.c9 = 11)))))

private def smallTenTest (p : Ten) : Bool :=
  decide (p.c0 ≤ 9) && decide (p.c1 ≤ 9) && decide (p.c2 ≤ 9) &&
  decide (p.c3 ≤ 9) && decide (p.c4 ≤ 9) && decide (p.c5 ≤ 9) &&
  decide (p.c6 ≤ 9) && decide (p.c7 ≤ 9) && decide (p.c8 ≤ 9) && decide (p.c9 ≤ 9)

private theorem smallTenTest_iff (p : Ten) :
    smallTenTest p = true ↔ SmallTen p := by
  simp only [smallTenTest, SmallTen, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem fourNineTest_iff (z : Nat) (q : Ten) :
    fourNineTest z q = true ↔ FourNineNext z q := by
  simp only [fourNineTest, FourNineNext, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, and_assoc, or_assoc]

private def qModel (z a b c : Nat) : Ten :=
  ngTen (ngTen (ngTen (seedTen 4 9 z) a) b) c

private def terminalModel (z a b c d e f : Nat) : Ten :=
  ngTen (ngTen (gTen (qModel z a b c) d) e) f

private def nextCheck (z : Nat) (q terminal : Ten) : Bool :=
  !smallTenTest terminal || fourNineTest z q

private theorem nextCheck_sound (z : Nat) (q terminal : Ten)
    (h : nextCheck z q terminal = true) (hs : SmallTen terminal) :
    FourNineNext z q := by
  have hb : smallTenTest terminal = true := (smallTenTest_iff terminal).mpr hs
  apply (fourNineTest_iff z q).mp
  simpa only [nextCheck, hb, Bool.not_true, Bool.false_or] using h

private theorem next_row_0 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (0) (qModel (0) a.val b.val c.val)
        (terminalModel (0) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_1 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (1) (qModel (1) a.val b.val c.val)
        (terminalModel (1) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_2 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (2) (qModel (2) a.val b.val c.val)
        (terminalModel (2) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_3 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (3) (qModel (3) a.val b.val c.val)
        (terminalModel (3) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_4 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (4) (qModel (4) a.val b.val c.val)
        (terminalModel (4) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_5 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (5) (qModel (5) a.val b.val c.val)
        (terminalModel (5) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_6 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (6) (qModel (6) a.val b.val c.val)
        (terminalModel (6) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_7 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (7) (qModel (7) a.val b.val c.val)
        (terminalModel (7) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_8 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (8) (qModel (8) a.val b.val c.val)
        (terminalModel (8) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_9 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (9) (qModel (9) a.val b.val c.val)
        (terminalModel (9) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_10 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (10) (qModel (10) a.val b.val c.val)
        (terminalModel (10) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_11 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (11) (qModel (11) a.val b.val c.val)
        (terminalModel (11) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_12 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (12) (qModel (12) a.val b.val c.val)
        (terminalModel (12) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_13 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (13) (qModel (13) a.val b.val c.val)
        (terminalModel (13) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_14 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (14) (qModel (14) a.val b.val c.val)
        (terminalModel (14) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_15 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (15) (qModel (15) a.val b.val c.val)
        (terminalModel (15) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_16 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (16) (qModel (16) a.val b.val c.val)
        (terminalModel (16) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_17 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (17) (qModel (17) a.val b.val c.val)
        (terminalModel (17) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem next_row_18 :
    ∀ (a b c d e f : Fin 2),
      nextCheck (18) (qModel (18) a.val b.val c.val)
        (terminalModel (18) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_next_checked :
    ∀ (z : Fin 19) (a b c d e f : Fin 2),
      nextCheck (z.val) (qModel (z.val) a.val b.val c.val)
        (terminalModel (z.val) a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 19 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 0) (qModel (i.val + 0) a.val b.val c.val)
        (terminalModel (i.val + 0) a.val b.val c.val d.val e.val f.val) = true)
    next_row_0
    (Fin.cases (motive := fun i : Fin 18 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 1) (qModel (i.val + 1) a.val b.val c.val)
        (terminalModel (i.val + 1) a.val b.val c.val d.val e.val f.val) = true)
    next_row_1
    (Fin.cases (motive := fun i : Fin 17 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 2) (qModel (i.val + 2) a.val b.val c.val)
        (terminalModel (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    next_row_2
    (Fin.cases (motive := fun i : Fin 16 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 3) (qModel (i.val + 3) a.val b.val c.val)
        (terminalModel (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    next_row_3
    (Fin.cases (motive := fun i : Fin 15 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 4) (qModel (i.val + 4) a.val b.val c.val)
        (terminalModel (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    next_row_4
    (Fin.cases (motive := fun i : Fin 14 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 5) (qModel (i.val + 5) a.val b.val c.val)
        (terminalModel (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    next_row_5
    (Fin.cases (motive := fun i : Fin 13 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 6) (qModel (i.val + 6) a.val b.val c.val)
        (terminalModel (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    next_row_6
    (Fin.cases (motive := fun i : Fin 12 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 7) (qModel (i.val + 7) a.val b.val c.val)
        (terminalModel (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    next_row_7
    (Fin.cases (motive := fun i : Fin 11 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 8) (qModel (i.val + 8) a.val b.val c.val)
        (terminalModel (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    next_row_8
    (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 9) (qModel (i.val + 9) a.val b.val c.val)
        (terminalModel (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    next_row_9
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 10) (qModel (i.val + 10) a.val b.val c.val)
        (terminalModel (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    next_row_10
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 11) (qModel (i.val + 11) a.val b.val c.val)
        (terminalModel (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    next_row_11
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 12) (qModel (i.val + 12) a.val b.val c.val)
        (terminalModel (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    next_row_12
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 13) (qModel (i.val + 13) a.val b.val c.val)
        (terminalModel (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    next_row_13
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 14) (qModel (i.val + 14) a.val b.val c.val)
        (terminalModel (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    next_row_14
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 15) (qModel (i.val + 15) a.val b.val c.val)
        (terminalModel (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    next_row_15
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 16) (qModel (i.val + 16) a.val b.val c.val)
        (terminalModel (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    next_row_16
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 17) (qModel (i.val + 17) a.val b.val c.val)
        (terminalModel (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    next_row_17
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2),
      nextCheck (i.val + 18) (qModel (i.val + 18) a.val b.val c.val)
        (terminalModel (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    next_row_18
    (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem finite_next (z : Fin 19) (a b c d e f : Fin 2)
    (hs : SmallTen (terminalModel z.val a.val b.val c.val d.val e.val f.val)) :
    FourNineNext z.val (qModel z.val a.val b.val c.val) := by
  exact nextCheck_sound z.val _ _ (finite_next_checked z a b c d e f) hs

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

private theorem delayed_eleven_bound (b : Nat) (hb : b ≤ 1) :
    (11 + b) % 10 ≤ 2 := by
  omega

private theorem incoming_nine_from_one (p b : Nat) (hp : p ≤ 11) (hb : b ≤ 1)
    (he : 9 = p % 10 + (1 + (p + b) / 10) % 10) : p = 8 := by
  have hl : p / 10 = 0 ∨ p / 10 = 1 := by omega
  have hh : (p + b) / 10 = 0 ∨ (p + b) / 10 = 1 := by omega
  rcases hl with hl | hl <;> rcases hh with hh | hh <;> omega

private theorem incoming_eight_from_eleven (a b : Nat) (ha : a ≤ 18) (hb : b ≤ 1)
    (he : 8 = (a + 1) % 10 + (11 + (a + b) / 10) % 10) :
    a = 6 ∨ a = 15 := by
  have hl : (a + 1) / 10 = 0 ∨ (a + 1) / 10 = 1 := by omega
  have hh : (a + b) / 10 = 0 ∨ (a + b) / 10 = 1 := by omega
  rcases hl with hl | hl <;> rcases hh with hh | hh <;> omega

private theorem delayed_six_fifteen (a b : Nat) (ha : a = 6 ∨ a = 15) (hb : b ≤ 1) :
    5 ≤ (a + b) % 10 ∧ (a + b) % 10 ≤ 7 := by
  rcases ha with rfl | rfl <;> omega

private theorem incoming_ninth_coupling (p b z : Nat)
    (hp0 : 5 ≤ p) (hp1 : p ≤ 16) (hb : b ≤ 1)
    (he : z = p % 10 + (8 + (p + b) / 10) % 10) :
    (z = 9 → p = 10) ∧ (z = 14 → p = 6 ∨ p = 15) ∧
    (z = 16 → p = 8) ∧ (z = 17 → p = 9 ∧ b = 0) ∧
    (z = 18 → p = 9 ∧ b = 1) := by
  have hl : p / 10 = 0 ∨ p / 10 = 1 := by omega
  have hh : (p + b) / 10 = 0 ∨ (p + b) / 10 = 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals intro hz
  all_goals rcases hl with hl | hl
  all_goals rcases hh with hh | hh
  all_goals omega

/-- Only the supplied SAME canonical A -> P -> U growing edges are used. -/
private theorem incoming_four_nine
    (A P U : Nat → Nat) (V W : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 15 ≤ V) (hWV : W = V + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hA0 : A 0 = 9) (hA1 : A 1 = 16) (hA2 : A 2 = 11) (hA3 : A 3 = 9)
    (hA4 : A 4 = 7) (hA5 : A 5 = 2) (hA6 : A 6 = 9) (hA7 : A 7 = 11)
    (hP0 : P 0 = 10) (hP1 : P 1 = 6) (hP2 : P 2 = 9) (hP3 : P 3 = 1)
    (hP4 : P 4 = 17) (hP5 : P 5 = 9) (hP6 : P 6 = 12) (hP7 : P 7 = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hU8 : U 8 = 9) :
    (A 8 = 6 ∨ A 8 = 15) ∧ P 8 = 8 ∧ 5 ≤ P 9 ∧ P 9 ≤ 16 ∧
    (U 9 = 9 → P 9 = 10) ∧ (U 9 = 14 → P 9 = 6 ∨ P 9 = 15) ∧
    (U 9 = 16 → P 9 = 8) ∧ (U 9 = 17 → P 9 = 9 ∧ carry P (W - 10) = 0) ∧
    (U 9 = 18 → P 9 = 9 ∧ carry P (W - 10) = 1) := by
  have hi7A : 7 < V := by omega
  have hi8A : 8 < V := by omega
  have hi9A : 9 < V := by omega
  have hi7P : 7 < W := by omega
  have hi8P : 8 < W := by omega
  have hi9P : 9 < W := by omega
  have hALow8 : carry A 8 = 1 := by
    simpa only [carry, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7]
  have hPLow8 : carry P 8 = 0 := by
    simpa only [carry, hP0, hP1, hP2, hP3, hP4, hP5, hP6, hP7]
  have hABit8 : carry A (V - 8) ≤ 1 :=
    carry_bounded A V hA.2.2.1 (V - 8) (Nat.sub_le V 8)
  have hABit9 : carry A (V - 9) ≤ 1 :=
    carry_bounded A V hA.2.2.1 (V - 9) (Nat.sub_le V 9)
  have hPBit9 : carry P (W - 9) ≤ 1 :=
    carry_bounded P W hP.2.2.1 (W - 9) (Nat.sub_le W 9)
  have hADelay7 : extended A V (V - 8) = (11 + carry A (V - 8)) % 10 := by
    simpa only [Nat.sub_sub, hA7] using folded_delay_update A V 7 hi7A hA.2.2.2.1
  have hPEmit8 := folded_emission_overflow A V 8 hi8A hGrowA
  rw [hAP 8 (by omega), hALow8, hADelay7] at hPEmit8
  have hDigit8 : (A 8 + 1) % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hDelayBound := delayed_eleven_bound (carry A (V - 8)) hABit8
  have hP8Bound : P 8 ≤ 11 := by omega
  have hPHigh8 : carry P (W - 8) = (P 8 + carry P (W - 9)) / 10 := by
    simpa only [Nat.sub_sub] using (folded_carry_transition P W 8 hi8P hP.2.2.2.1).2
  have hPDelay7 : extended P W (W - 8) = (1 + carry P (W - 8)) % 10 := by
    simpa only [Nat.sub_sub, hP7] using folded_delay_update P W 7 hi7P hP.2.2.2.1
  have hUEmit8 := folded_emission_overflow P W 8 hi8P hGrowP
  rw [hPU 8 (by omega), hU8, hPLow8, Nat.add_zero, hPDelay7, hPHigh8] at hUEmit8
  have hP8 : P 8 = 8 := incoming_nine_from_one (P 8) (carry P (W - 9)) hP8Bound hPBit9 hUEmit8
  have hAHigh8 : carry A (V - 8) = (A 8 + carry A (V - 9)) / 10 := by
    simpa only [Nat.sub_sub] using (folded_carry_transition A V 8 hi8A hA.2.2.2.1).2
  have hA8 : A 8 = 6 ∨ A 8 = 15 := by
    apply incoming_eight_from_eleven (A 8) (carry A (V - 9)) (hA.2.2.1 8 hi8A) hABit9
    simpa only [hP8, hAHigh8] using hPEmit8
  have hADelay8 : extended A V (V - 9) = (A 8 + carry A (V - 9)) % 10 := by
    simpa only [Nat.sub_sub] using folded_delay_update A V 8 hi8A hA.2.2.2.1
  have hPEmit9 := folded_emission_overflow A V 9 hi9A hGrowA
  rw [hAP 9 (by omega), hADelay8] at hPEmit9
  have hDigit9 : (A 9 + carry A 9) % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hDelay9 := delayed_six_fifteen (A 8) (carry A (V - 9)) hA8 hABit9
  have hP9lo : 5 ≤ P 9 := by omega
  have hP9hi : P 9 ≤ 16 := by omega
  have hPLow9 : carry P 9 = 0 := by
    change (P 8 + carry P 8) / 10 = 0
    rw [hP8, hPLow8]
  have hPBit10 : carry P (W - 10) ≤ 1 :=
    carry_bounded P W hP.2.2.1 (W - 10) (Nat.sub_le W 10)
  have hPHigh9 : carry P (W - 9) = (P 9 + carry P (W - 10)) / 10 := by
    simpa only [Nat.sub_sub] using (folded_carry_transition P W 9 hi9P hP.2.2.2.1).2
  have hPDelay8 : extended P W (W - 9) = (8 + carry P (W - 9)) % 10 := by
    simpa only [Nat.sub_sub, hP8] using folded_delay_update P W 8 hi8P hP.2.2.2.1
  have hUEmit9 := folded_emission_overflow P W 9 hi9P hGrowP
  rw [hPU 9 (by omega), hPLow9, Nat.add_zero, hPDelay8, hPHigh9] at hUEmit9
  have hCoupling := incoming_ninth_coupling (P 9) (carry P (W - 10)) (U 9)
    hP9lo hP9hi hPBit10 hUEmit9
  exact ⟨hA8, hP8, hP9lo, hP9hi, hCoupling⟩

private theorem physical_next_support
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 10 ≤ L)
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
    (hUfive : U 5 = 8) (hUsix : U 6 = 3) (hUseven : U 7 = 4) (hUeight : U 8 = 9) :
    FourNineNext (U 9) (readTen (Q U L)) := by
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
  have hseed : readTen U = seedTen 4 9 z.val := by
    apply ten_ext
    · exact hUzero
    · exact hUone
    · exact hUtwo
    · exact hUthree
    · exact hUfour
    · exact hUfive
    · exact hUsix
    · exact hUseven
    · exact hUeight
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
  have hresult := finite_next z a b c d e f hDsmall
  rw [hQread]
  exact hresult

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


/-- SAME-history necessary U8 restriction; no finite-prefix realizability is asserted. -/

/-- One further actual column, with the SAME two growing predecessors retained. -/
theorem actual196_0001000_ten_eight_four_nine_next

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
    columnSum d L 7 = 4 → columnSum d L 8 = 9 →
      ((Q (columnSum d L) L 6 = 9 ∧ Q (columnSum d L) L 7 = 9 ∧ Q (columnSum d L) L 8 = 9 ∧
        (((columnSum d L 9 = 9 ∨ columnSum d L 9 = 14 ∨ columnSum d L 9 = 17) ∧ Q (columnSum d L) L 9 = 9) ∨
         (columnSum d L 9 = 16 ∧ (Q (columnSum d L) L 9 = 9 ∨ Q (columnSum d L) L 9 = 10 ∨
          Q (columnSum d L) L 9 = 11 ∨ Q (columnSum d L) L 9 = 14 ∨ Q (columnSum d L) L 9 = 15 ∨ Q (columnSum d L) L 9 = 16)))) ∨
       (Q (columnSum d L) L 6 = 10 ∧ Q (columnSum d L) L 7 = 0 ∧ Q (columnSum d L) L 8 = 0 ∧
        (((columnSum d L 9 = 9 ∨ columnSum d L 9 = 14) ∧ Q (columnSum d L) L 9 = 0) ∨
         (columnSum d L 9 = 17 ∧ (Q (columnSum d L) L 9 = 0 ∨ Q (columnSum d L) L 9 = 1 ∨ Q (columnSum d L) L 9 = 2 ∨ Q (columnSum d L) L 9 = 4)) ∨
         (columnSum d L 9 = 18 ∧ (Q (columnSum d L) L 9 = 5 ∨ Q (columnSum d L) L 9 = 6 ∨ Q (columnSum d L) L 9 = 7 ∨
          Q (columnSum d L) L 9 = 9 ∨ Q (columnSum d L) L 9 = 10 ∨ Q (columnSum d L) L 9 = 11))))) ∧
      (∃ (a p : Nat → Nat) (V W : Nat),
        Canonical (orbit 196 (t - 2)) a V ∧ Canonical (orbit 196 (t - 1)) p W ∧
        15 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
        carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
        (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
        (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
        (columnSum a V 8 = 6 ∨ columnSum a V 8 = 15) ∧ columnSum p W 8 = 8 ∧
        5 ≤ columnSum p W 9 ∧ columnSum p W 9 ≤ 16 ∧
        (columnSum d L 9 = 9 → columnSum p W 9 = 10) ∧
        (columnSum d L 9 = 14 → columnSum p W 9 = 6 ∨ columnSum p W 9 = 15) ∧
        (columnSum d L 9 = 16 → columnSum p W 9 = 8) ∧
        (columnSum d L 9 = 17 → columnSum p W 9 = 9 ∧ carry (columnSum p W) (W - 10) = 0) ∧
        (columnSum d L 9 = 18 → columnSum p W 9 = 9 ∧ carry (columnSum p W) (W - 10) = 1)) := by
  intro hUfour hUfive hUseven hUeight
  have hContinuation :=
    OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  rcases hContinuation with hsmall | ⟨_hUfour, _hLeight, _hUsixBound, hCases⟩
  · exact False.elim ((by decide : ¬ (9 : Nat) ≤ 8)
      (by simpa only [hUfour] using hsmall))
  · rcases hCases with hEight | hNine
    · obtain ⟨_hUfive, hUsix, _hAzero, _hBzero, _hCone, _hDone,
        _hQthree, _hQfour, _hQfive, _hQlarge, hLten, _hNextCases,
        a, p, V, W, ha, hp, hVeight, hWV, hLW, hGrowA, hGrowP,
        hAP, hPU, hGrand, hPred, _hPcut⟩ := hEight
      have hAad : Admissible V (columnSum a V) :=
        NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
      have hPad : Admissible W (columnSum p W) :=
        NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
      have hGrand' : [columnSum a V 0, columnSum a V 1, columnSum a V 2, columnSum a V 3,
          columnSum a V 4, columnSum a V 5, columnSum a V 6, columnSum a V 7] = [9,16,11,9,7,2,9,11] := by
        simpa only [hUseven] using hGrand
      have hPred' : [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3,
          columnSum p W 4, columnSum p W 5, columnSum p W 6, columnSum p W 7] = [10,6,9,1,17,9,12,1] := by
        simpa only [hUseven] using hPred
      obtain ⟨hA0,hA1,hA2,hA3,hA4,hA5,hA6,hA7⟩ :=
        first_eight_coordinates (columnSum a V) 9 16 11 9 7 2 9 11 hGrand'
      obtain ⟨hP0,hP1,hP2,hP3,hP4,hP5,hP6,hP7⟩ :=
        first_eight_coordinates (columnSum p W) 10 6 9 1 17 9 12 1 hPred'
      have hVfifteen : 15 ≤ V := grand_width_fifteen (columnSum a V) V 4 hAad hVeight
        (by decide) hA1 hA2 hA4 hA5 hA6 hA7
      have hIncoming := incoming_four_nine (columnSum a V) (columnSum p W) (columnSum d L) V W
        hAad hPad hVfifteen hWV hGrowA hGrowP
        hA0 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hP0 hP1 hP2 hP3 hP4 hP5 hP6 hP7 hAP hPU hUeight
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
      have hSupport := physical_next_support (columnSum d L) L hU hLten
        hcU hcT hcR hg h0 h1 hsmall hUzero hUone hUtwo hUthree hUfour hUfive hUsix hUseven hUeight
      constructor
      · simpa only [FourNineNext, readTen] using hSupport
      · exact ⟨a,p,V,W,ha,hp,hVfifteen,hWV,hLW,hGrowA,hGrowP,hAP,hPU,
          hIncoming.1,hIncoming.2.1,hIncoming.2.2.1,hIncoming.2.2.2⟩
    · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
      exact False.elim ((by decide : (8 : Nat) ≠ 9) hcontr)

#print axioms actual196_0001000_ten_eight_four_nine_next

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext
