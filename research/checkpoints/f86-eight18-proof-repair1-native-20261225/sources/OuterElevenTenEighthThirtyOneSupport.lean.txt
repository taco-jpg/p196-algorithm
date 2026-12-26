import P196.Actual196NongrowthAdjacency.OuterElevenTenEighthNinthCompatibility

/-! SOURCE_ONLY_UNCOMPILED.
The original 35-pair argument is retained inside this module, with its seven
universal finite implications replaced by 70 bounded closed Boolean rows.
The only imported new theorem is the still-pending Eight42 compatibility
theorem. Its four exclusions are applied to the SAME original t, d, and L.
All 17 original binders and 14 premises are unchanged. This source establishes
necessary support only; it asserts no finite-prefix or actual-word witness.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEighthThirtyOneSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000


private structure Nine where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat
  c8 : Nat

private theorem nine_ext (p q : Nine)
    (h0 : p.c0 = q.c0)
    (h1 : p.c1 = q.c1)
    (h2 : p.c2 = q.c2)
    (h3 : p.c3 = q.c3)
    (h4 : p.c4 = q.c4)
    (h5 : p.c5 = q.c5)
    (h6 : p.c6 = q.c6)
    (h7 : p.c7 = q.c7)
    (h8 : p.c8 = q.c8) : p = q := by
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
  rfl

private def readNine (q : Nat → Nat) : Nine :=
  ⟨q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8⟩

private def seedNine (x y : Nat) : Nine := ⟨1, 7, 15, 10, 9, 8, 3, x, y⟩

private def lowNine (p : Nine) : Nine :=
  let l0 := 0
  let l1 := (p.c0 + l0) / 10
  let l2 := (p.c1 + l1) / 10
  let l3 := (p.c2 + l2) / 10
  let l4 := (p.c3 + l3) / 10
  let l5 := (p.c4 + l4) / 10
  let l6 := (p.c5 + l5) / 10
  let l7 := (p.c6 + l6) / 10
  let l8 := (p.c7 + l7) / 10
  ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8⟩

private def highNine (p : Nine) (a : Nat) : Nine :=
  let h8 := (p.c8 + a) / 10
  let h7 := (p.c7 + h8) / 10
  let h6 := (p.c6 + h7) / 10
  let h5 := (p.c5 + h6) / 10
  let h4 := (p.c4 + h5) / 10
  let h3 := (p.c3 + h4) / 10
  let h2 := (p.c2 + h3) / 10
  let h1 := (p.c1 + h2) / 10
  let h0 := (p.c0 + h1) / 10
  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

private def ngNine (p : Nine) (a : Nat) : Nine :=
  let l := lowNine p
  let h := highNine p a
  ⟨(p.c0 + l.c0) % 10 + (p.c0 + h.c1) % 10, (p.c1 + l.c1) % 10 + (p.c1 + h.c2) % 10, (p.c2 + l.c2) % 10 + (p.c2 + h.c3) % 10, (p.c3 + l.c3) % 10 + (p.c3 + h.c4) % 10, (p.c4 + l.c4) % 10 + (p.c4 + h.c5) % 10, (p.c5 + l.c5) % 10 + (p.c5 + h.c6) % 10, (p.c6 + l.c6) % 10 + (p.c6 + h.c7) % 10, (p.c7 + l.c7) % 10 + (p.c7 + h.c8) % 10, (p.c8 + l.c8) % 10 + (p.c8 + a) % 10⟩

private def gNine (p : Nine) (a : Nat) : Nine :=
  let l := lowNine p
  let h := highNine p a
  ⟨(p.c0 + l.c0) % 10 + 1, (p.c1 + l.c1) % 10 + (p.c0 + h.c1) % 10, (p.c2 + l.c2) % 10 + (p.c1 + h.c2) % 10, (p.c3 + l.c3) % 10 + (p.c2 + h.c3) % 10, (p.c4 + l.c4) % 10 + (p.c3 + h.c4) % 10, (p.c5 + l.c5) % 10 + (p.c4 + h.c5) % 10, (p.c6 + l.c6) % 10 + (p.c5 + h.c6) % 10, (p.c7 + l.c7) % 10 + (p.c6 + h.c7) % 10, (p.c8 + l.c8) % 10 + (p.c7 + h.c8) % 10⟩

private abbrev SmallNine (p : Nine) : Prop :=
  p.c0 ≤ 9 ∧ p.c1 ≤ 9 ∧ p.c2 ≤ 9 ∧ p.c3 ≤ 9 ∧ p.c4 ≤ 9 ∧ p.c5 ≤ 9 ∧ p.c6 ≤ 9 ∧ p.c7 ≤ 9 ∧ p.c8 ≤ 9

private abbrev EightEighthSupport (x y : Nat) (q : Nine) : Prop :=
  (x = 4 ∧ y = 9 ∧
    ((q.c6 = 9 ∧ q.c7 = 9 ∧ q.c8 = 9) ∨
     (q.c6 = 10 ∧ q.c7 = 0 ∧ q.c8 = 0))) ∨
  (x = 6 ∧ (y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 9 ∨ y = 12 ∨ y = 13)) ∨
  (x = 7 ∧ (y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11)) ∨
  (x = 8 ∧ (y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 ∨ y = 14)) ∨
  (x = 9 ∧
    ((y = 7 ∧ q.c6 = 10 ∧ q.c7 = 15 ∧ q.c8 = 9) ∨
     ((y = 9 ∨ y = 14) ∧ q.c6 = 14 ∧ q.c7 = 0 ∧ q.c8 = 0))) ∨
  (x = 10 ∧ (y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 17)) ∨
  (x = 11 ∧ (y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13))


private def smallNineTest (p : Nine) : Bool :=
  decide (p.c0 ≤ 9) && decide (p.c1 ≤ 9) && decide (p.c2 ≤ 9) &&
  decide (p.c3 ≤ 9) && decide (p.c4 ≤ 9) && decide (p.c5 ≤ 9) &&
  decide (p.c6 ≤ 9) && decide (p.c7 ≤ 9) && decide (p.c8 ≤ 9)

private def eighthSupportTest (x y : Nat) (q : Nine) : Bool :=
  (decide (x = 4) && decide (y = 9) &&
    ((decide (q.c6 = 9) && decide (q.c7 = 9) && decide (q.c8 = 9)) ||
     (decide (q.c6 = 10) && decide (q.c7 = 0) && decide (q.c8 = 0)))) ||
  (decide (x = 6) && (decide (y = 4) || decide (y = 5) || decide (y = 6) ||
    decide (y = 7) || decide (y = 9) || decide (y = 12) || decide (y = 13))) ||
  (decide (x = 7) && (decide (y = 5) || decide (y = 6) || decide (y = 7) ||
    decide (y = 8) || decide (y = 9) || decide (y = 10) || decide (y = 11))) ||
  (decide (x = 8) && (decide (y = 7) || decide (y = 8) || decide (y = 9) ||
    decide (y = 10) || decide (y = 11) || decide (y = 12) || decide (y = 13) || decide (y = 14))) ||
  (decide (x = 9) &&
    ((decide (y = 7) && decide (q.c6 = 10) && decide (q.c7 = 15) && decide (q.c8 = 9)) ||
     ((decide (y = 9) || decide (y = 14)) && decide (q.c6 = 14) &&
       decide (q.c7 = 0) && decide (q.c8 = 0)))) ||
  (decide (x = 10) && (decide (y = 8) || decide (y = 9) || decide (y = 10) || decide (y = 17))) ||
  (decide (x = 11) && (decide (y = 9) || decide (y = 10) || decide (y = 11) ||
    decide (y = 12) || decide (y = 13)))

private theorem smallNineTest_iff (p : Nine) :
    smallNineTest p = true ↔ SmallNine p := by
  simp only [smallNineTest, SmallNine, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem eighthSupportTest_iff (x y : Nat) (q : Nine) :
    eighthSupportTest x y q = true ↔ EightEighthSupport x y q := by
  simp only [eighthSupportTest, EightEighthSupport, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, and_assoc, or_assoc]

private def qNineModel (x y a b c : Nat) : Nine :=
  ngNine (ngNine (ngNine (seedNine x y) a) b) c

private def terminalNineModel (x y a b c d e f : Nat) : Nine :=
  ngNine (ngNine (gNine (qNineModel x y a b c) d) e) f

private def eighthCheck (x y : Nat) (q terminal : Nine) : Bool :=
  !smallNineTest terminal || eighthSupportTest x y q

private theorem eighthCheck_sound (x y : Nat) (q terminal : Nine)
    (h : eighthCheck x y q terminal = true) (hs : SmallNine terminal) :
    EightEighthSupport x y q := by
  have hb : smallNineTest terminal = true := (smallNineTest_iff terminal).mpr hs
  apply (eighthSupportTest_iff x y q).mp
  simpa only [eighthCheck, hb, Bool.not_true, Bool.false_or] using h

private theorem eighth_row_4_0 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (2) (qNineModel 4 (2) a.val b.val c.val)
        (terminalNineModel 4 (2) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_4_1 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (3) (qNineModel 4 (3) a.val b.val c.val)
        (terminalNineModel 4 (3) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_4_2 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (4) (qNineModel 4 (4) a.val b.val c.val)
        (terminalNineModel 4 (4) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_4_3 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (5) (qNineModel 4 (5) a.val b.val c.val)
        (terminalNineModel 4 (5) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_4_4 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (6) (qNineModel 4 (6) a.val b.val c.val)
        (terminalNineModel 4 (6) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_4_5 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (7) (qNineModel 4 (7) a.val b.val c.val)
        (terminalNineModel 4 (7) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_4_6 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (8) (qNineModel 4 (8) a.val b.val c.val)
        (terminalNineModel 4 (8) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_4_7 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (9) (qNineModel 4 (9) a.val b.val c.val)
        (terminalNineModel 4 (9) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_4_8 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (10) (qNineModel 4 (10) a.val b.val c.val)
        (terminalNineModel 4 (10) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_4_9 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (11) (qNineModel 4 (11) a.val b.val c.val)
        (terminalNineModel 4 (11) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_eighth_checked_4 :
    ∀ (z : Fin 10) (a b c d e f : Fin 2),
      eighthCheck 4 (z.val + 2) (qNineModel 4 (z.val + 2) a.val b.val c.val)
        (terminalNineModel 4 (z.val + 2) a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (i.val + 2) (qNineModel 4 (i.val + 2) a.val b.val c.val)
        (terminalNineModel 4 (i.val + 2) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_4_0
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (i.val + 3) (qNineModel 4 (i.val + 3) a.val b.val c.val)
        (terminalNineModel 4 (i.val + 3) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_4_1
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (i.val + 4) (qNineModel 4 (i.val + 4) a.val b.val c.val)
        (terminalNineModel 4 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_4_2
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (i.val + 5) (qNineModel 4 (i.val + 5) a.val b.val c.val)
        (terminalNineModel 4 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_4_3
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (i.val + 6) (qNineModel 4 (i.val + 6) a.val b.val c.val)
        (terminalNineModel 4 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_4_4
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (i.val + 7) (qNineModel 4 (i.val + 7) a.val b.val c.val)
        (terminalNineModel 4 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_4_5
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (i.val + 8) (qNineModel 4 (i.val + 8) a.val b.val c.val)
        (terminalNineModel 4 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_4_6
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (i.val + 9) (qNineModel 4 (i.val + 9) a.val b.val c.val)
        (terminalNineModel 4 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_4_7
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (i.val + 10) (qNineModel 4 (i.val + 10) a.val b.val c.val)
        (terminalNineModel 4 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_4_8
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2),
      eighthCheck 4 (i.val + 11) (qNineModel 4 (i.val + 11) a.val b.val c.val)
        (terminalNineModel 4 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_4_9
    (fun i : Fin 0 => Fin.elim0 i)))))))))))

private theorem eighth_row_6_0 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (4) (qNineModel 6 (4) a.val b.val c.val)
        (terminalNineModel 6 (4) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_6_1 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (5) (qNineModel 6 (5) a.val b.val c.val)
        (terminalNineModel 6 (5) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_6_2 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (6) (qNineModel 6 (6) a.val b.val c.val)
        (terminalNineModel 6 (6) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_6_3 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (7) (qNineModel 6 (7) a.val b.val c.val)
        (terminalNineModel 6 (7) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_6_4 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (8) (qNineModel 6 (8) a.val b.val c.val)
        (terminalNineModel 6 (8) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_6_5 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (9) (qNineModel 6 (9) a.val b.val c.val)
        (terminalNineModel 6 (9) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_6_6 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (10) (qNineModel 6 (10) a.val b.val c.val)
        (terminalNineModel 6 (10) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_6_7 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (11) (qNineModel 6 (11) a.val b.val c.val)
        (terminalNineModel 6 (11) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_6_8 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (12) (qNineModel 6 (12) a.val b.val c.val)
        (terminalNineModel 6 (12) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_6_9 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (13) (qNineModel 6 (13) a.val b.val c.val)
        (terminalNineModel 6 (13) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_eighth_checked_6 :
    ∀ (z : Fin 10) (a b c d e f : Fin 2),
      eighthCheck 6 (z.val + 4) (qNineModel 6 (z.val + 4) a.val b.val c.val)
        (terminalNineModel 6 (z.val + 4) a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (i.val + 4) (qNineModel 6 (i.val + 4) a.val b.val c.val)
        (terminalNineModel 6 (i.val + 4) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_6_0
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (i.val + 5) (qNineModel 6 (i.val + 5) a.val b.val c.val)
        (terminalNineModel 6 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_6_1
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (i.val + 6) (qNineModel 6 (i.val + 6) a.val b.val c.val)
        (terminalNineModel 6 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_6_2
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (i.val + 7) (qNineModel 6 (i.val + 7) a.val b.val c.val)
        (terminalNineModel 6 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_6_3
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (i.val + 8) (qNineModel 6 (i.val + 8) a.val b.val c.val)
        (terminalNineModel 6 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_6_4
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (i.val + 9) (qNineModel 6 (i.val + 9) a.val b.val c.val)
        (terminalNineModel 6 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_6_5
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (i.val + 10) (qNineModel 6 (i.val + 10) a.val b.val c.val)
        (terminalNineModel 6 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_6_6
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (i.val + 11) (qNineModel 6 (i.val + 11) a.val b.val c.val)
        (terminalNineModel 6 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_6_7
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (i.val + 12) (qNineModel 6 (i.val + 12) a.val b.val c.val)
        (terminalNineModel 6 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_6_8
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2),
      eighthCheck 6 (i.val + 13) (qNineModel 6 (i.val + 13) a.val b.val c.val)
        (terminalNineModel 6 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_6_9
    (fun i : Fin 0 => Fin.elim0 i)))))))))))

private theorem eighth_row_7_0 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (5) (qNineModel 7 (5) a.val b.val c.val)
        (terminalNineModel 7 (5) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_7_1 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (6) (qNineModel 7 (6) a.val b.val c.val)
        (terminalNineModel 7 (6) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_7_2 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (7) (qNineModel 7 (7) a.val b.val c.val)
        (terminalNineModel 7 (7) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_7_3 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (8) (qNineModel 7 (8) a.val b.val c.val)
        (terminalNineModel 7 (8) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_7_4 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (9) (qNineModel 7 (9) a.val b.val c.val)
        (terminalNineModel 7 (9) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_7_5 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (10) (qNineModel 7 (10) a.val b.val c.val)
        (terminalNineModel 7 (10) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_7_6 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (11) (qNineModel 7 (11) a.val b.val c.val)
        (terminalNineModel 7 (11) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_7_7 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (12) (qNineModel 7 (12) a.val b.val c.val)
        (terminalNineModel 7 (12) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_7_8 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (13) (qNineModel 7 (13) a.val b.val c.val)
        (terminalNineModel 7 (13) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_7_9 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (14) (qNineModel 7 (14) a.val b.val c.val)
        (terminalNineModel 7 (14) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_eighth_checked_7 :
    ∀ (z : Fin 10) (a b c d e f : Fin 2),
      eighthCheck 7 (z.val + 5) (qNineModel 7 (z.val + 5) a.val b.val c.val)
        (terminalNineModel 7 (z.val + 5) a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (i.val + 5) (qNineModel 7 (i.val + 5) a.val b.val c.val)
        (terminalNineModel 7 (i.val + 5) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_7_0
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (i.val + 6) (qNineModel 7 (i.val + 6) a.val b.val c.val)
        (terminalNineModel 7 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_7_1
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (i.val + 7) (qNineModel 7 (i.val + 7) a.val b.val c.val)
        (terminalNineModel 7 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_7_2
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (i.val + 8) (qNineModel 7 (i.val + 8) a.val b.val c.val)
        (terminalNineModel 7 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_7_3
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (i.val + 9) (qNineModel 7 (i.val + 9) a.val b.val c.val)
        (terminalNineModel 7 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_7_4
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (i.val + 10) (qNineModel 7 (i.val + 10) a.val b.val c.val)
        (terminalNineModel 7 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_7_5
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (i.val + 11) (qNineModel 7 (i.val + 11) a.val b.val c.val)
        (terminalNineModel 7 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_7_6
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (i.val + 12) (qNineModel 7 (i.val + 12) a.val b.val c.val)
        (terminalNineModel 7 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_7_7
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (i.val + 13) (qNineModel 7 (i.val + 13) a.val b.val c.val)
        (terminalNineModel 7 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_7_8
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2),
      eighthCheck 7 (i.val + 14) (qNineModel 7 (i.val + 14) a.val b.val c.val)
        (terminalNineModel 7 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_7_9
    (fun i : Fin 0 => Fin.elim0 i)))))))))))

private theorem eighth_row_8_0 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (6) (qNineModel 8 (6) a.val b.val c.val)
        (terminalNineModel 8 (6) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_8_1 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (7) (qNineModel 8 (7) a.val b.val c.val)
        (terminalNineModel 8 (7) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_8_2 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (8) (qNineModel 8 (8) a.val b.val c.val)
        (terminalNineModel 8 (8) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_8_3 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (9) (qNineModel 8 (9) a.val b.val c.val)
        (terminalNineModel 8 (9) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_8_4 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (10) (qNineModel 8 (10) a.val b.val c.val)
        (terminalNineModel 8 (10) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_8_5 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (11) (qNineModel 8 (11) a.val b.val c.val)
        (terminalNineModel 8 (11) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_8_6 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (12) (qNineModel 8 (12) a.val b.val c.val)
        (terminalNineModel 8 (12) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_8_7 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (13) (qNineModel 8 (13) a.val b.val c.val)
        (terminalNineModel 8 (13) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_8_8 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (14) (qNineModel 8 (14) a.val b.val c.val)
        (terminalNineModel 8 (14) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_8_9 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (15) (qNineModel 8 (15) a.val b.val c.val)
        (terminalNineModel 8 (15) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_eighth_checked_8 :
    ∀ (z : Fin 10) (a b c d e f : Fin 2),
      eighthCheck 8 (z.val + 6) (qNineModel 8 (z.val + 6) a.val b.val c.val)
        (terminalNineModel 8 (z.val + 6) a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (i.val + 6) (qNineModel 8 (i.val + 6) a.val b.val c.val)
        (terminalNineModel 8 (i.val + 6) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_8_0
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (i.val + 7) (qNineModel 8 (i.val + 7) a.val b.val c.val)
        (terminalNineModel 8 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_8_1
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (i.val + 8) (qNineModel 8 (i.val + 8) a.val b.val c.val)
        (terminalNineModel 8 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_8_2
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (i.val + 9) (qNineModel 8 (i.val + 9) a.val b.val c.val)
        (terminalNineModel 8 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_8_3
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (i.val + 10) (qNineModel 8 (i.val + 10) a.val b.val c.val)
        (terminalNineModel 8 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_8_4
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (i.val + 11) (qNineModel 8 (i.val + 11) a.val b.val c.val)
        (terminalNineModel 8 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_8_5
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (i.val + 12) (qNineModel 8 (i.val + 12) a.val b.val c.val)
        (terminalNineModel 8 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_8_6
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (i.val + 13) (qNineModel 8 (i.val + 13) a.val b.val c.val)
        (terminalNineModel 8 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_8_7
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (i.val + 14) (qNineModel 8 (i.val + 14) a.val b.val c.val)
        (terminalNineModel 8 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_8_8
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2),
      eighthCheck 8 (i.val + 15) (qNineModel 8 (i.val + 15) a.val b.val c.val)
        (terminalNineModel 8 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_8_9
    (fun i : Fin 0 => Fin.elim0 i)))))))))))

private theorem eighth_row_9_0 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (7) (qNineModel 9 (7) a.val b.val c.val)
        (terminalNineModel 9 (7) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_9_1 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (8) (qNineModel 9 (8) a.val b.val c.val)
        (terminalNineModel 9 (8) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_9_2 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (9) (qNineModel 9 (9) a.val b.val c.val)
        (terminalNineModel 9 (9) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_9_3 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (10) (qNineModel 9 (10) a.val b.val c.val)
        (terminalNineModel 9 (10) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_9_4 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (11) (qNineModel 9 (11) a.val b.val c.val)
        (terminalNineModel 9 (11) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_9_5 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (12) (qNineModel 9 (12) a.val b.val c.val)
        (terminalNineModel 9 (12) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_9_6 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (13) (qNineModel 9 (13) a.val b.val c.val)
        (terminalNineModel 9 (13) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_9_7 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (14) (qNineModel 9 (14) a.val b.val c.val)
        (terminalNineModel 9 (14) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_9_8 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (15) (qNineModel 9 (15) a.val b.val c.val)
        (terminalNineModel 9 (15) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_9_9 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (16) (qNineModel 9 (16) a.val b.val c.val)
        (terminalNineModel 9 (16) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_eighth_checked_9 :
    ∀ (z : Fin 10) (a b c d e f : Fin 2),
      eighthCheck 9 (z.val + 7) (qNineModel 9 (z.val + 7) a.val b.val c.val)
        (terminalNineModel 9 (z.val + 7) a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (i.val + 7) (qNineModel 9 (i.val + 7) a.val b.val c.val)
        (terminalNineModel 9 (i.val + 7) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_9_0
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (i.val + 8) (qNineModel 9 (i.val + 8) a.val b.val c.val)
        (terminalNineModel 9 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_9_1
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (i.val + 9) (qNineModel 9 (i.val + 9) a.val b.val c.val)
        (terminalNineModel 9 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_9_2
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (i.val + 10) (qNineModel 9 (i.val + 10) a.val b.val c.val)
        (terminalNineModel 9 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_9_3
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (i.val + 11) (qNineModel 9 (i.val + 11) a.val b.val c.val)
        (terminalNineModel 9 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_9_4
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (i.val + 12) (qNineModel 9 (i.val + 12) a.val b.val c.val)
        (terminalNineModel 9 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_9_5
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (i.val + 13) (qNineModel 9 (i.val + 13) a.val b.val c.val)
        (terminalNineModel 9 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_9_6
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (i.val + 14) (qNineModel 9 (i.val + 14) a.val b.val c.val)
        (terminalNineModel 9 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_9_7
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (i.val + 15) (qNineModel 9 (i.val + 15) a.val b.val c.val)
        (terminalNineModel 9 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_9_8
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2),
      eighthCheck 9 (i.val + 16) (qNineModel 9 (i.val + 16) a.val b.val c.val)
        (terminalNineModel 9 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_9_9
    (fun i : Fin 0 => Fin.elim0 i)))))))))))

private theorem eighth_row_10_0 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (8) (qNineModel 10 (8) a.val b.val c.val)
        (terminalNineModel 10 (8) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_10_1 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (9) (qNineModel 10 (9) a.val b.val c.val)
        (terminalNineModel 10 (9) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_10_2 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (10) (qNineModel 10 (10) a.val b.val c.val)
        (terminalNineModel 10 (10) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_10_3 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (11) (qNineModel 10 (11) a.val b.val c.val)
        (terminalNineModel 10 (11) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_10_4 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (12) (qNineModel 10 (12) a.val b.val c.val)
        (terminalNineModel 10 (12) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_10_5 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (13) (qNineModel 10 (13) a.val b.val c.val)
        (terminalNineModel 10 (13) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_10_6 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (14) (qNineModel 10 (14) a.val b.val c.val)
        (terminalNineModel 10 (14) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_10_7 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (15) (qNineModel 10 (15) a.val b.val c.val)
        (terminalNineModel 10 (15) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_10_8 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (16) (qNineModel 10 (16) a.val b.val c.val)
        (terminalNineModel 10 (16) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_10_9 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (17) (qNineModel 10 (17) a.val b.val c.val)
        (terminalNineModel 10 (17) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_eighth_checked_10 :
    ∀ (z : Fin 10) (a b c d e f : Fin 2),
      eighthCheck 10 (z.val + 8) (qNineModel 10 (z.val + 8) a.val b.val c.val)
        (terminalNineModel 10 (z.val + 8) a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (i.val + 8) (qNineModel 10 (i.val + 8) a.val b.val c.val)
        (terminalNineModel 10 (i.val + 8) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_10_0
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (i.val + 9) (qNineModel 10 (i.val + 9) a.val b.val c.val)
        (terminalNineModel 10 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_10_1
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (i.val + 10) (qNineModel 10 (i.val + 10) a.val b.val c.val)
        (terminalNineModel 10 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_10_2
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (i.val + 11) (qNineModel 10 (i.val + 11) a.val b.val c.val)
        (terminalNineModel 10 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_10_3
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (i.val + 12) (qNineModel 10 (i.val + 12) a.val b.val c.val)
        (terminalNineModel 10 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_10_4
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (i.val + 13) (qNineModel 10 (i.val + 13) a.val b.val c.val)
        (terminalNineModel 10 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_10_5
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (i.val + 14) (qNineModel 10 (i.val + 14) a.val b.val c.val)
        (terminalNineModel 10 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_10_6
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (i.val + 15) (qNineModel 10 (i.val + 15) a.val b.val c.val)
        (terminalNineModel 10 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_10_7
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (i.val + 16) (qNineModel 10 (i.val + 16) a.val b.val c.val)
        (terminalNineModel 10 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_10_8
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2),
      eighthCheck 10 (i.val + 17) (qNineModel 10 (i.val + 17) a.val b.val c.val)
        (terminalNineModel 10 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_10_9
    (fun i : Fin 0 => Fin.elim0 i)))))))))))

private theorem eighth_row_11_0 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (9) (qNineModel 11 (9) a.val b.val c.val)
        (terminalNineModel 11 (9) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_11_1 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (10) (qNineModel 11 (10) a.val b.val c.val)
        (terminalNineModel 11 (10) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_11_2 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (11) (qNineModel 11 (11) a.val b.val c.val)
        (terminalNineModel 11 (11) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_11_3 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (12) (qNineModel 11 (12) a.val b.val c.val)
        (terminalNineModel 11 (12) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_11_4 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (13) (qNineModel 11 (13) a.val b.val c.val)
        (terminalNineModel 11 (13) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_11_5 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (14) (qNineModel 11 (14) a.val b.val c.val)
        (terminalNineModel 11 (14) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_11_6 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (15) (qNineModel 11 (15) a.val b.val c.val)
        (terminalNineModel 11 (15) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_11_7 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (16) (qNineModel 11 (16) a.val b.val c.val)
        (terminalNineModel 11 (16) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_11_8 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (17) (qNineModel 11 (17) a.val b.val c.val)
        (terminalNineModel 11 (17) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem eighth_row_11_9 :
    ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (18) (qNineModel 11 (18) a.val b.val c.val)
        (terminalNineModel 11 (18) a.val b.val c.val d.val e.val f.val) = true := by
  have hEmpty (P : Fin 0 → Prop) : (∀ i, P i) ↔ True :=
    ⟨fun _ => True.intro, fun _ i => Fin.elim0 i⟩
  simp only [Fin.forall_fin_succ, hEmpty, and_true, true_and]
  repeat' apply And.intro
  all_goals rfl

private theorem finite_eighth_checked_11 :
    ∀ (z : Fin 10) (a b c d e f : Fin 2),
      eighthCheck 11 (z.val + 9) (qNineModel 11 (z.val + 9) a.val b.val c.val)
        (terminalNineModel 11 (z.val + 9) a.val b.val c.val d.val e.val f.val) = true := by
  exact (Fin.cases (motive := fun i : Fin 10 => ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (i.val + 9) (qNineModel 11 (i.val + 9) a.val b.val c.val)
        (terminalNineModel 11 (i.val + 9) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_11_0
    (Fin.cases (motive := fun i : Fin 9 => ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (i.val + 10) (qNineModel 11 (i.val + 10) a.val b.val c.val)
        (terminalNineModel 11 (i.val + 10) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_11_1
    (Fin.cases (motive := fun i : Fin 8 => ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (i.val + 11) (qNineModel 11 (i.val + 11) a.val b.val c.val)
        (terminalNineModel 11 (i.val + 11) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_11_2
    (Fin.cases (motive := fun i : Fin 7 => ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (i.val + 12) (qNineModel 11 (i.val + 12) a.val b.val c.val)
        (terminalNineModel 11 (i.val + 12) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_11_3
    (Fin.cases (motive := fun i : Fin 6 => ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (i.val + 13) (qNineModel 11 (i.val + 13) a.val b.val c.val)
        (terminalNineModel 11 (i.val + 13) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_11_4
    (Fin.cases (motive := fun i : Fin 5 => ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (i.val + 14) (qNineModel 11 (i.val + 14) a.val b.val c.val)
        (terminalNineModel 11 (i.val + 14) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_11_5
    (Fin.cases (motive := fun i : Fin 4 => ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (i.val + 15) (qNineModel 11 (i.val + 15) a.val b.val c.val)
        (terminalNineModel 11 (i.val + 15) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_11_6
    (Fin.cases (motive := fun i : Fin 3 => ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (i.val + 16) (qNineModel 11 (i.val + 16) a.val b.val c.val)
        (terminalNineModel 11 (i.val + 16) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_11_7
    (Fin.cases (motive := fun i : Fin 2 => ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (i.val + 17) (qNineModel 11 (i.val + 17) a.val b.val c.val)
        (terminalNineModel 11 (i.val + 17) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_11_8
    (Fin.cases (motive := fun i : Fin 1 => ∀ (a b c d e f : Fin 2),
      eighthCheck 11 (i.val + 18) (qNineModel 11 (i.val + 18) a.val b.val c.val)
        (terminalNineModel 11 (i.val + 18) a.val b.val c.val d.val e.val f.val) = true)
    eighth_row_11_9
    (fun i : Fin 0 => Fin.elim0 i)))))))))))

private theorem finite_eighth_4 :
    ∀ (z : Fin 10) (a b c d e f : Fin 2),
      let y := 2 + z.val
      let q := ngNine (ngNine (ngNine (seedNine 4 y) a.val) b.val) c.val
      SmallNine (ngNine (ngNine (gNine q d.val) e.val) f.val) →
      EightEighthSupport 4 y q := by
  intro z a b c d e f
  dsimp only
  intro hs
  have hy : z.val + 2 = 2 + z.val := Nat.add_comm _ _
  have hCheck : eighthCheck 4 (2 + z.val) (qNineModel 4 (2 + z.val) a.val b.val c.val)
        (terminalNineModel 4 (2 + z.val) a.val b.val c.val d.val e.val f.val) = true := by
    simpa only [hy] using finite_eighth_checked_4 z a b c d e f
  exact eighthCheck_sound 4 (2 + z.val) _ _ hCheck hs

private theorem finite_eighth_6 :
    ∀ (z : Fin 10) (a b c d e f : Fin 2),
      let y := 4 + z.val
      let q := ngNine (ngNine (ngNine (seedNine 6 y) a.val) b.val) c.val
      SmallNine (ngNine (ngNine (gNine q d.val) e.val) f.val) →
      EightEighthSupport 6 y q := by
  intro z a b c d e f
  dsimp only
  intro hs
  have hy : z.val + 4 = 4 + z.val := Nat.add_comm _ _
  have hCheck : eighthCheck 6 (4 + z.val) (qNineModel 6 (4 + z.val) a.val b.val c.val)
        (terminalNineModel 6 (4 + z.val) a.val b.val c.val d.val e.val f.val) = true := by
    simpa only [hy] using finite_eighth_checked_6 z a b c d e f
  exact eighthCheck_sound 6 (4 + z.val) _ _ hCheck hs

private theorem finite_eighth_7 :
    ∀ (z : Fin 10) (a b c d e f : Fin 2),
      let y := 5 + z.val
      let q := ngNine (ngNine (ngNine (seedNine 7 y) a.val) b.val) c.val
      SmallNine (ngNine (ngNine (gNine q d.val) e.val) f.val) →
      EightEighthSupport 7 y q := by
  intro z a b c d e f
  dsimp only
  intro hs
  have hy : z.val + 5 = 5 + z.val := Nat.add_comm _ _
  have hCheck : eighthCheck 7 (5 + z.val) (qNineModel 7 (5 + z.val) a.val b.val c.val)
        (terminalNineModel 7 (5 + z.val) a.val b.val c.val d.val e.val f.val) = true := by
    simpa only [hy] using finite_eighth_checked_7 z a b c d e f
  exact eighthCheck_sound 7 (5 + z.val) _ _ hCheck hs

private theorem finite_eighth_8 :
    ∀ (z : Fin 10) (a b c d e f : Fin 2),
      let y := 6 + z.val
      let q := ngNine (ngNine (ngNine (seedNine 8 y) a.val) b.val) c.val
      SmallNine (ngNine (ngNine (gNine q d.val) e.val) f.val) →
      EightEighthSupport 8 y q := by
  intro z a b c d e f
  dsimp only
  intro hs
  have hy : z.val + 6 = 6 + z.val := Nat.add_comm _ _
  have hCheck : eighthCheck 8 (6 + z.val) (qNineModel 8 (6 + z.val) a.val b.val c.val)
        (terminalNineModel 8 (6 + z.val) a.val b.val c.val d.val e.val f.val) = true := by
    simpa only [hy] using finite_eighth_checked_8 z a b c d e f
  exact eighthCheck_sound 8 (6 + z.val) _ _ hCheck hs

private theorem finite_eighth_9 :
    ∀ (z : Fin 10) (a b c d e f : Fin 2),
      let y := 7 + z.val
      let q := ngNine (ngNine (ngNine (seedNine 9 y) a.val) b.val) c.val
      SmallNine (ngNine (ngNine (gNine q d.val) e.val) f.val) →
      EightEighthSupport 9 y q := by
  intro z a b c d e f
  dsimp only
  intro hs
  have hy : z.val + 7 = 7 + z.val := Nat.add_comm _ _
  have hCheck : eighthCheck 9 (7 + z.val) (qNineModel 9 (7 + z.val) a.val b.val c.val)
        (terminalNineModel 9 (7 + z.val) a.val b.val c.val d.val e.val f.val) = true := by
    simpa only [hy] using finite_eighth_checked_9 z a b c d e f
  exact eighthCheck_sound 9 (7 + z.val) _ _ hCheck hs

private theorem finite_eighth_10 :
    ∀ (z : Fin 10) (a b c d e f : Fin 2),
      let y := 8 + z.val
      let q := ngNine (ngNine (ngNine (seedNine 10 y) a.val) b.val) c.val
      SmallNine (ngNine (ngNine (gNine q d.val) e.val) f.val) →
      EightEighthSupport 10 y q := by
  intro z a b c d e f
  dsimp only
  intro hs
  have hy : z.val + 8 = 8 + z.val := Nat.add_comm _ _
  have hCheck : eighthCheck 10 (8 + z.val) (qNineModel 10 (8 + z.val) a.val b.val c.val)
        (terminalNineModel 10 (8 + z.val) a.val b.val c.val d.val e.val f.val) = true := by
    simpa only [hy] using finite_eighth_checked_10 z a b c d e f
  exact eighthCheck_sound 10 (8 + z.val) _ _ hCheck hs

private theorem finite_eighth_11 :
    ∀ (z : Fin 10) (a b c d e f : Fin 2),
      let y := 9 + z.val
      let q := ngNine (ngNine (ngNine (seedNine 11 y) a.val) b.val) c.val
      SmallNine (ngNine (ngNine (gNine q d.val) e.val) f.val) →
      EightEighthSupport 11 y q := by
  intro z a b c d e f
  dsimp only
  intro hs
  have hy : z.val + 9 = 9 + z.val := Nat.add_comm _ _
  have hCheck : eighthCheck 11 (9 + z.val) (qNineModel 11 (9 + z.val) a.val b.val c.val)
        (terminalNineModel 11 (9 + z.val) a.val b.val c.val d.val e.val f.val) = true := by
    simpa only [hy] using finite_eighth_checked_11 z a b c d e f
  exact eighthCheck_sound 11 (9 + z.val) _ _ hCheck hs

private theorem finite_eighth_certificate (x : Nat)
    (hx : x = 4 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11) :
    ∀ (z : Fin 10) (a b c d e f : Fin 2),
      let y := x - 2 + z.val
      let q := ngNine (ngNine (ngNine (seedNine x y) a.val) b.val) c.val
      SmallNine (ngNine (ngNine (gNine q d.val) e.val) f.val) →
      EightEighthSupport x y q := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact finite_eighth_4
  · exact finite_eighth_6
  · exact finite_eighth_7
  · exact finite_eighth_8
  · exact finite_eighth_9
  · exact finite_eighth_10
  · exact finite_eighth_11


private theorem lowNine_actual (q : Nat → Nat) :
    lowNine (readNine q) =
      ⟨carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8⟩ := by
  rfl

private theorem highNine_actual (q : Nat → Nat) (L : Nat)
    (hL : 9 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i)) :
    highNine (readNine q) (carry q (L - 9)) =
      ⟨carry q L, carry q (L - 1), carry q (L - 2), carry q (L - 3), carry q (L - 4), carry q (L - 5), carry q (L - 6), carry q (L - 7), carry q (L - 8)⟩ := by
  have h0 : carry q L =
      (q 0 + carry q (L - 1)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 9) hL) hs).2
  have h1 : carry q (L - 1) =
      (q 1 + carry q (L - 2)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 9) hL) hs).2
  have h2 : carry q (L - 2) =
      (q 2 + carry q (L - 3)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 9) hL) hs).2
  have h3 : carry q (L - 3) =
      (q 3 + carry q (L - 4)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 9) hL) hs).2
  have h4 : carry q (L - 4) =
      (q 4 + carry q (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 9) hL) hs).2
  have h5 : carry q (L - 5) =
      (q 5 + carry q (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 9) hL) hs).2
  have h6 : carry q (L - 6) =
      (q 6 + carry q (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 6
        (Nat.lt_of_lt_of_le (by decide : 6 < 9) hL) hs).2
  have h7 : carry q (L - 7) =
      (q 7 + carry q (L - 8)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 7
        (Nat.lt_of_lt_of_le (by decide : 7 < 9) hL) hs).2
  have h8 : carry q (L - 8) =
      (q 8 + carry q (L - 9)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 8
        (Nat.lt_of_lt_of_le (by decide : 8 < 9) hL) hs).2
  apply nine_ext <;> simp only [highNine, readNine, h0, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem ngNine_actual (q : Nat → Nat) (L : Nat)
    (hL : 9 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 0) :
    readNine (nextColumns q L) = ngNine (readNine q) (carry q (L - 9)) := by
  have hl := lowNine_actual q
  have hh := highNine_actual q L hL hs
  apply nine_ext
  · change nextColumns q L 0 =
      (q 0 + (lowNine (readNine q)).c0) % 10 +
      (q 0 + (highNine (readNine q) (carry q (L - 9))).c1) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 9) hL) hs hc
  · change nextColumns q L 1 =
      (q 1 + (lowNine (readNine q)).c1) % 10 +
      (q 1 + (highNine (readNine q) (carry q (L - 9))).c2) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 9) hL) hs hc
  · change nextColumns q L 2 =
      (q 2 + (lowNine (readNine q)).c2) % 10 +
      (q 2 + (highNine (readNine q) (carry q (L - 9))).c3) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 9) hL) hs hc
  · change nextColumns q L 3 =
      (q 3 + (lowNine (readNine q)).c3) % 10 +
      (q 3 + (highNine (readNine q) (carry q (L - 9))).c4) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 9) hL) hs hc
  · change nextColumns q L 4 =
      (q 4 + (lowNine (readNine q)).c4) % 10 +
      (q 4 + (highNine (readNine q) (carry q (L - 9))).c5) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 9) hL) hs hc
  · change nextColumns q L 5 =
      (q 5 + (lowNine (readNine q)).c5) % 10 +
      (q 5 + (highNine (readNine q) (carry q (L - 9))).c6) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 9) hL) hs hc
  · change nextColumns q L 6 =
      (q 6 + (lowNine (readNine q)).c6) % 10 +
      (q 6 + (highNine (readNine q) (carry q (L - 9))).c7) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 6
        (Nat.lt_of_lt_of_le (by decide : 6 < 9) hL) hs hc
  · change nextColumns q L 7 =
      (q 7 + (lowNine (readNine q)).c7) % 10 +
      (q 7 + (highNine (readNine q) (carry q (L - 9))).c8) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 7
        (Nat.lt_of_lt_of_le (by decide : 7 < 9) hL) hs hc
  · change nextColumns q L 8 =
      (q 8 + (lowNine (readNine q)).c8) % 10 +
      (q 8 + carry q (L - 9)) % 10
    rw [hl]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 8
        (Nat.lt_of_lt_of_le (by decide : 8 < 9) hL) hs hc

private theorem gNine_actual (q : Nat → Nat) (L : Nat)
    (hL : 9 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 1) :
    readNine (nextColumns q L) = gNine (readNine q) (carry q (L - 9)) := by
  have hl := lowNine_actual q
  have hh := highNine_actual q L hL hs
  apply nine_ext
  · change nextColumns q L 0 =
      (q 0 + (lowNine (readNine q)).c0) % 10 + 1
    rw [hl]
    simpa only [Nat.sub_zero, extended, Nat.lt_irrefl, if_false, hc] using
      folded_emission_overflow q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 9) hL) hc
  · change nextColumns q L 1 =
      (q 1 + (lowNine (readNine q)).c1) % 10 +
      (q 0 + (highNine (readNine q) (carry q (L - 9))).c1) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 0
      (Nat.lt_of_lt_of_le (by decide : 0 < 9) hL) hs
    have he := folded_emission_overflow q L 1
      (Nat.lt_of_lt_of_le (by decide : 1 < 9) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 2 =
      (q 2 + (lowNine (readNine q)).c2) % 10 +
      (q 1 + (highNine (readNine q) (carry q (L - 9))).c2) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 1
      (Nat.lt_of_lt_of_le (by decide : 1 < 9) hL) hs
    have he := folded_emission_overflow q L 2
      (Nat.lt_of_lt_of_le (by decide : 2 < 9) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 3 =
      (q 3 + (lowNine (readNine q)).c3) % 10 +
      (q 2 + (highNine (readNine q) (carry q (L - 9))).c3) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 2
      (Nat.lt_of_lt_of_le (by decide : 2 < 9) hL) hs
    have he := folded_emission_overflow q L 3
      (Nat.lt_of_lt_of_le (by decide : 3 < 9) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 4 =
      (q 4 + (lowNine (readNine q)).c4) % 10 +
      (q 3 + (highNine (readNine q) (carry q (L - 9))).c4) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 3
      (Nat.lt_of_lt_of_le (by decide : 3 < 9) hL) hs
    have he := folded_emission_overflow q L 4
      (Nat.lt_of_lt_of_le (by decide : 4 < 9) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 5 =
      (q 5 + (lowNine (readNine q)).c5) % 10 +
      (q 4 + (highNine (readNine q) (carry q (L - 9))).c5) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 4
      (Nat.lt_of_lt_of_le (by decide : 4 < 9) hL) hs
    have he := folded_emission_overflow q L 5
      (Nat.lt_of_lt_of_le (by decide : 5 < 9) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 6 =
      (q 6 + (lowNine (readNine q)).c6) % 10 +
      (q 5 + (highNine (readNine q) (carry q (L - 9))).c6) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 5
      (Nat.lt_of_lt_of_le (by decide : 5 < 9) hL) hs
    have he := folded_emission_overflow q L 6
      (Nat.lt_of_lt_of_le (by decide : 6 < 9) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 7 =
      (q 7 + (lowNine (readNine q)).c7) % 10 +
      (q 6 + (highNine (readNine q) (carry q (L - 9))).c7) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 6
      (Nat.lt_of_lt_of_le (by decide : 6 < 9) hL) hs
    have he := folded_emission_overflow q L 7
      (Nat.lt_of_lt_of_le (by decide : 7 < 9) hL) hc
    rw [hd] at he
    simpa only [Nat.sub_sub, Nat.sub_zero] using he
  · change nextColumns q L 8 =
      (q 8 + (lowNine (readNine q)).c8) % 10 +
      (q 7 + (highNine (readNine q) (carry q (L - 9))).c8) % 10
    rw [hl, hh]
    have hd := folded_delay_update q L 7
      (Nat.lt_of_lt_of_le (by decide : 7 < 9) hL) hs
    have he := folded_emission_overflow q L 8
      (Nat.lt_of_lt_of_le (by decide : 8 < 9) hL) hc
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

private theorem scalar_incoming_eighth (x p v y : Nat)
    (hx0 : 4 ≤ x) (hx1 : x ≤ 11)
    (hp0 : 1 ≤ p) (hp1 : p ≤ 18) (hv : v ≤ 1)
    (he : y = p % 10 + (x - 3 + (p + v) / 10) % 10) :
    x - 2 ≤ y ∧ y ≤ x + 7 := by
  have hquot : (p + v) / 10 ≤ 1 := by omega
  have hdelay : x - 3 + (p + v) / 10 < 10 := by omega
  have hmod : (x - 3 + (p + v) / 10) % 10 =
      x - 3 + (p + v) / 10 := Nat.mod_eq_of_lt hdelay
  have hpmBound : p % 10 ≤ 9 := by omega
  rw [hmod] at he
  by_cases hp10 : p < 10
  · have hpm : p % 10 = p := Nat.mod_eq_of_lt hp10
    rw [hpm] at he
    omega
  · have hq1 : (p + v) / 10 = 1 := by omega
    rw [hq1] at he
    omega

/-- Both emissions use the SAME A -> P -> U growing history. -/
private theorem incoming_eighth_range
    (A P U : Nat → Nat) (V W x : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 15 ≤ V) (hWV : W = V + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hx0 : 4 ≤ x) (hx1 : x ≤ 11) (hA7 : A 7 = x + 7)
    (hP0 : P 0 = 10) (hP1 : P 1 = 6) (hP2 : P 2 = 9)
    (hP3 : P 3 = 1) (hP4 : P 4 = 17) (hP5 : P 5 = 9)
    (hP6 : P 6 = 12) (hP7 : P 7 = x - 3)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) :
    x - 2 ≤ U 8 ∧ U 8 ≤ x + 7 := by
  have hi7A : 7 < V := by omega
  have hi8A : 8 < V := by omega
  have hi7P : 7 < W := by omega
  have hi8P : 8 < W := by omega
  have hbitA : carry A (V - 8) ≤ 1 :=
    carry_bounded A V hA.2.2.1 (V - 8) (Nat.sub_le V 8)
  have hdelayA : extended A V (V - 8) =
      (x + 7 + carry A (V - 8)) % 10 := by
    simpa only [Nat.sub_sub, hA7] using
      folded_delay_update A V 7 hi7A hA.2.2.2.1
  have hdelayLower : 1 ≤ (x + 7 + carry A (V - 8)) % 10 := by
    omega
  have hPemit := folded_emission_overflow A V 8 hi8A hGrowA
  rw [hAP 8 (by omega), hdelayA] at hPemit
  have hP8lower : 1 ≤ P 8 := by omega
  have hP8upper : P 8 ≤ 18 := hP.2.2.1 8 hi8P
  have hLow1 : carry P 1 = 1 := by
    change (P 0 + 0) / 10 = 1
    simp only [hP0]
  have hLow2 : carry P 2 = 0 := by
    change (P 1 + carry P 1) / 10 = 0
    simp only [hP1, hLow1]
  have hLow3 : carry P 3 = 0 := by
    change (P 2 + carry P 2) / 10 = 0
    simp only [hP2, hLow2]
  have hLow4 : carry P 4 = 0 := by
    change (P 3 + carry P 3) / 10 = 0
    simp only [hP3, hLow3]
  have hLow5 : carry P 5 = 1 := by
    change (P 4 + carry P 4) / 10 = 1
    simp only [hP4, hLow4]
  have hLow6 : carry P 6 = 1 := by
    change (P 5 + carry P 5) / 10 = 1
    simp only [hP5, hLow5]
  have hLow7 : carry P 7 = 1 := by
    change (P 6 + carry P 6) / 10 = 1
    simp only [hP6, hLow6]
  have hLow8 : carry P 8 = 0 := by
    change (P 7 + carry P 7) / 10 = 0
    rw [hP7, hLow7]
    omega
  have hHigh8 : carry P (W - 8) =
      (P 8 + carry P (W - 9)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition P W 8 hi8P hP.2.2.2.1).2
  have hdelayP : extended P W (W - 8) =
      (x - 3 + carry P (W - 8)) % 10 := by
    simpa only [Nat.sub_sub, hP7] using
      folded_delay_update P W 7 hi7P hP.2.2.2.1
  have hUemit := folded_emission_overflow P W 8 hi8P hGrowP
  rw [hPU 8 (by omega), hLow8, Nat.add_zero, hdelayP, hHigh8] at hUemit
  exact scalar_incoming_eighth x (P 8) (carry P (W - 9)) (U 8)
    hx0 hx1 hP8lower hP8upper
    (carry_bounded P W hP.2.2.1 (W - 9) (Nat.sub_le W 9)) hUemit


private theorem physical_eighth_support
    (U : Nat → Nat) (L x : Nat) (hU : Admissible L U) (hL : 9 ≤ L)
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
    (hx0 : 4 ≤ x) (hx1 : x ≤ 11)
    (hxcases : x = 4 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11)
    (hy0 : x - 2 ≤ U 8) (hy1 : U 8 ≤ x + 7) :
    EightEighthSupport x (U 8) (readNine (Q U L)) := by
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
  have hLg : 9 ≤ L + 1 := Nat.le_trans hL (Nat.le_succ L)
  let z : Fin 10 := ⟨U 8 - (x - 2), by omega⟩
  have hY : U 8 = x - 2 + z.val := by
    change U 8 = x - 2 + (U 8 - (x - 2))
    omega
  let a : Fin 2 := ⟨carry U (L - 9), Nat.lt_succ_of_le
    (carry_bounded U L hU.2.2.1 (L - 9) (Nat.sub_le L 9))⟩
  let b : Fin 2 := ⟨carry (T U L) (L - 9), Nat.lt_succ_of_le
    (carry_bounded (T U L) L hT.2.2.1 (L - 9) (Nat.sub_le L 9))⟩
  let c : Fin 2 := ⟨carry (R U L) (L - 9), Nat.lt_succ_of_le
    (carry_bounded (R U L) L hR.2.2.1 (L - 9) (Nat.sub_le L 9))⟩
  let d : Fin 2 := ⟨carry (Q U L) (L - 9), Nat.lt_succ_of_le
    (carry_bounded (Q U L) L hQad.2.2.1 (L - 9) (Nat.sub_le L 9))⟩
  let e : Fin 2 := ⟨carry B ((L + 1) - 9), Nat.lt_succ_of_le
    (carry_bounded B (L + 1) hB.2.2.1 ((L + 1) - 9)
      (Nat.sub_le (L + 1) 9))⟩
  let f : Fin 2 := ⟨carry C ((L + 1) - 9), Nat.lt_succ_of_le
    (carry_bounded C (L + 1) hC.2.2.1 ((L + 1) - 9)
      (Nat.sub_le (L + 1) 9))⟩
  have hseed : readNine U = seedNine x (x - 2 + z.val) := by
    apply nine_ext
    · exact hUzero
    · exact hUone
    · exact hUtwo
    · exact hUthree
    · exact hUfour
    · exact hUfive
    · exact hUsix
    · exact hUseven
    · exact hY
  have hTread := ngNine_actual U L hL hU.2.2.2.1 hcU
  change readNine (T U L) = ngNine (readNine U) a.val at hTread
  rw [hseed] at hTread
  have hRread := ngNine_actual (T U L) L hL hT.2.2.2.1 hcT
  change readNine (R U L) = ngNine (readNine (T U L)) b.val at hRread
  rw [hTread] at hRread
  have hQread := ngNine_actual (R U L) L hL hR.2.2.2.1 hcR
  change readNine (Q U L) = ngNine (readNine (R U L)) c.val at hQread
  rw [hRread] at hQread
  have hBread := gNine_actual (Q U L) L hL hQad.2.2.2.1 hg
  change readNine B = gNine (readNine (Q U L)) d.val at hBread
  rw [hQread] at hBread
  have hCread := ngNine_actual B (L + 1) hLg hB.2.2.2.1 h0
  change readNine C = ngNine (readNine B) e.val at hCread
  rw [hBread] at hCread
  have hDread := ngNine_actual C (L + 1) hLg hC.2.2.2.1 h1
  change readNine D = ngNine (readNine C) f.val at hDread
  rw [hCread] at hDread
  have hDsmall : SmallNine (readNine D) := by
    exact ⟨hsmall 0 (Nat.lt_of_lt_of_le (by decide : 0 < 9) hLg),
      hsmall 1 (Nat.lt_of_lt_of_le (by decide : 1 < 9) hLg),
      hsmall 2 (Nat.lt_of_lt_of_le (by decide : 2 < 9) hLg),
      hsmall 3 (Nat.lt_of_lt_of_le (by decide : 3 < 9) hLg),
      hsmall 4 (Nat.lt_of_lt_of_le (by decide : 4 < 9) hLg),
      hsmall 5 (Nat.lt_of_lt_of_le (by decide : 5 < 9) hLg),
      hsmall 6 (Nat.lt_of_lt_of_le (by decide : 6 < 9) hLg),
      hsmall 7 (Nat.lt_of_lt_of_le (by decide : 7 < 9) hLg),
      hsmall 8 (Nat.lt_of_lt_of_le (by decide : 8 < 9) hLg)⟩
  rw [hDread] at hDsmall
  have hresult := finite_eighth_certificate x hxcases z a b c d e f hDsmall
  rw [hY, hQread]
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
private theorem original_thirty_five_support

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
      17 ≤ L ∧
      ((columnSum d L 7 = 4 ∧ columnSum d L 8 = 9 ∧
          ((Q (columnSum d L) L 6 = 9 ∧ Q (columnSum d L) L 7 = 9 ∧ Q (columnSum d L) L 8 = 9) ∨
           (Q (columnSum d L) L 6 = 10 ∧ Q (columnSum d L) L 7 = 0 ∧ Q (columnSum d L) L 8 = 0))) ∨
        (columnSum d L 7 = 6 ∧ (columnSum d L 8 = 4 ∨ columnSum d L 8 = 5 ∨ columnSum d L 8 = 6 ∨ columnSum d L 8 = 7 ∨ columnSum d L 8 = 9 ∨ columnSum d L 8 = 12 ∨ columnSum d L 8 = 13)) ∨
        (columnSum d L 7 = 7 ∧ (columnSum d L 8 = 5 ∨ columnSum d L 8 = 6 ∨ columnSum d L 8 = 7 ∨ columnSum d L 8 = 8 ∨ columnSum d L 8 = 9 ∨ columnSum d L 8 = 10 ∨ columnSum d L 8 = 11)) ∨
        (columnSum d L 7 = 8 ∧ (columnSum d L 8 = 7 ∨ columnSum d L 8 = 8 ∨ columnSum d L 8 = 9 ∨ columnSum d L 8 = 10 ∨ columnSum d L 8 = 11 ∨ columnSum d L 8 = 12 ∨ columnSum d L 8 = 13 ∨ columnSum d L 8 = 14)) ∨
        (columnSum d L 7 = 9 ∧
          ((columnSum d L 8 = 7 ∧ Q (columnSum d L) L 6 = 10 ∧ Q (columnSum d L) L 7 = 15 ∧ Q (columnSum d L) L 8 = 9) ∨
           ((columnSum d L 8 = 9 ∨ columnSum d L 8 = 14) ∧ Q (columnSum d L) L 6 = 14 ∧ Q (columnSum d L) L 7 = 0 ∧ Q (columnSum d L) L 8 = 0))) ∨
        (columnSum d L 7 = 10 ∧ (columnSum d L 8 = 8 ∨ columnSum d L 8 = 9 ∨ columnSum d L 8 = 10 ∨ columnSum d L 8 = 17)) ∨
        (columnSum d L 7 = 11 ∧ (columnSum d L 8 = 9 ∨ columnSum d L 8 = 10 ∨ columnSum d L 8 = 11 ∨ columnSum d L 8 = 12 ∨ columnSum d L 8 = 13))) := by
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
      obtain ⟨_hA0, hA1, hA2, _hA3, hA4, hA5, hA6, hA7⟩ :=
        first_eight_coordinates (columnSum a V) 9 16 11 9 7 2 9
          (columnSum d L 7 + 7) hGrand
      obtain ⟨hP0, hP1, hP2, hP3, hP4, hP5, hP6, hP7⟩ :=
        first_eight_coordinates (columnSum p W) 10 6 9 1 17 9 12
          (columnSum d L 7 - 3) hPred
      have hVfifteen : 15 ≤ V :=
        grand_width_fifteen (columnSum a V) V (columnSum d L 7)
          hGrandAd hVeight hXlo hA1 hA2 hA4 hA5 hA6 hA7
      have hLseventeen : 17 ≤ L := by omega
      have hRange := incoming_eighth_range
        (columnSum a V) (columnSum p W) (columnSum d L) V W (columnSum d L 7)
        hGrandAd hPredAd hVfifteen hWV hGrowA hGrowP hXlo hXhi hA7
        hP0 hP1 hP2 hP3 hP4 hP5 hP6 hP7 hAP hPU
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
      have hSupport := physical_eighth_support
        (columnSum d L) L (columnSum d L 7) hU
        (Nat.le_trans (by decide : 9 ≤ 17) hLseventeen)
        hcU hcT hcR hg h0 h1 hsmall hUzero hUone hUtwo hUthree
        hUfour hUfive hUsix rfl hXlo hXhi hXcases hRange.1 hRange.2
      refine ⟨hLseventeen, ?_⟩
      simpa only [EightEighthSupport, readNine] using hSupport
    · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
      exact False.elim ((by decide : (8 : Nat) ≠ 9) hcontr)

/- The preserved original35 result is private; the selected endpoint is audited below. -/

private abbrev ThirtyOneSupport (x y : Nat) (q : Nine) : Prop :=
  (x = 4 ∧ y = 9 ∧
    ((q.c6 = 9 ∧ q.c7 = 9 ∧ q.c8 = 9) ∨
     (q.c6 = 10 ∧ q.c7 = 0 ∧ q.c8 = 0))) ∨
  (x = 6 ∧ (y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 9 ∨ y = 12 ∨ y = 13)) ∨
  (x = 7 ∧ (y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11)) ∨
  (x = 8 ∧ (y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 ∨ y = 14)) ∨
  (x = 9 ∧
    ((y = 7 ∧ q.c6 = 10 ∧ q.c7 = 15 ∧ q.c8 = 9) ∨
     ((y = 9 ∨ y = 14) ∧ q.c6 = 14 ∧ q.c7 = 0 ∧ q.c8 = 0))) ∨
  (x = 10 ∧ (y = 8 ∨ y = 9 ∨ y = 17)) ∨
  (x = 11 ∧ (y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13))

private theorem remove_four_pairs (x y : Nat) (q : Nine)
    (hs : EightEighthSupport x y q)
    (h67 : x = 6 → y ≠ 7) (h75 : x = 7 → y ≠ 5)
    (h1010 : x = 10 → y ≠ 10) (h119 : x = 11 → y ≠ 9) :
    ThirtyOneSupport x y q := by
  rcases hs with h4 | h6 | h7 | h8 | h9 | h10 | h11
  · exact Or.inl h4
  · obtain ⟨hx, hy⟩ := h6
    have hn : y ≠ 7 := h67 hx
    have hy' : y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 9 ∨ y = 12 ∨ y = 13 := by
      simpa only [hn, or_false, false_or] using hy
    exact Or.inr (Or.inl ⟨hx, hy'⟩)
  · obtain ⟨hx, hy⟩ := h7
    have hn : y ≠ 5 := h75 hx
    have hy' : y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 := by
      simpa only [hn, or_false, false_or] using hy
    exact Or.inr (Or.inr (Or.inl ⟨hx, hy'⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h8)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9))))
  · obtain ⟨hx, hy⟩ := h10
    have hn : y ≠ 10 := h1010 hx
    have hy' : y = 8 ∨ y = 9 ∨ y = 17 := by
      simpa only [hn, or_false, false_or] using hy
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy'⟩)))))
  · obtain ⟨hx, hy⟩ := h11
    have hn : y ≠ 9 := h119 hx
    have hy' : y = 10 ∨ y = 11 ∨ y = 12 ∨ y = 13 := by
      simpa only [hn, or_false, false_or] using hy
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hy'⟩)))))

/-- The original SAME-history support with four independently derived pairs removed. -/
theorem actual196_0001000_ten_eighth_thirty_one_support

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
      17 ≤ L ∧
      ((columnSum d L 7 = 4 ∧ columnSum d L 8 = 9 ∧
          ((Q (columnSum d L) L 6 = 9 ∧ Q (columnSum d L) L 7 = 9 ∧ Q (columnSum d L) L 8 = 9) ∨
           (Q (columnSum d L) L 6 = 10 ∧ Q (columnSum d L) L 7 = 0 ∧ Q (columnSum d L) L 8 = 0))) ∨
        (columnSum d L 7 = 6 ∧ (columnSum d L 8 = 4 ∨ columnSum d L 8 = 5 ∨ columnSum d L 8 = 6 ∨ columnSum d L 8 = 9 ∨ columnSum d L 8 = 12 ∨ columnSum d L 8 = 13)) ∨
        (columnSum d L 7 = 7 ∧ (columnSum d L 8 = 6 ∨ columnSum d L 8 = 7 ∨ columnSum d L 8 = 8 ∨ columnSum d L 8 = 9 ∨ columnSum d L 8 = 10 ∨ columnSum d L 8 = 11)) ∨
        (columnSum d L 7 = 8 ∧ (columnSum d L 8 = 7 ∨ columnSum d L 8 = 8 ∨ columnSum d L 8 = 9 ∨ columnSum d L 8 = 10 ∨ columnSum d L 8 = 11 ∨ columnSum d L 8 = 12 ∨ columnSum d L 8 = 13 ∨ columnSum d L 8 = 14)) ∨
        (columnSum d L 7 = 9 ∧
          ((columnSum d L 8 = 7 ∧ Q (columnSum d L) L 6 = 10 ∧ Q (columnSum d L) L 7 = 15 ∧ Q (columnSum d L) L 8 = 9) ∨
           ((columnSum d L 8 = 9 ∨ columnSum d L 8 = 14) ∧ Q (columnSum d L) L 6 = 14 ∧ Q (columnSum d L) L 7 = 0 ∧ Q (columnSum d L) L 8 = 0))) ∨
        (columnSum d L 7 = 10 ∧ (columnSum d L 8 = 8 ∨ columnSum d L 8 = 9 ∨ columnSum d L 8 = 17)) ∨
        (columnSum d L 7 = 11 ∧ (columnSum d L 8 = 10 ∨ columnSum d L 8 = 11 ∨ columnSum d L 8 = 12 ∨ columnSum d L 8 = 13))) := by
  intro hUfour hUfive
  obtain ⟨hWidth, hOld⟩ := original_thirty_five_support
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree hUfour hUfive
  have hNew :=
    OuterElevenTenEighthNinthCompatibility.actual196_0001000_ten_eighth_ninth_compatibility
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree hUfour hUfive
  have hOldModel : EightEighthSupport (columnSum d L 7) (columnSum d L 8)
      (readNine (Q (columnSum d L) L)) := by
    simpa only [EightEighthSupport, readNine] using hOld
  have hFinal := remove_four_pairs (columnSum d L 7) (columnSum d L 8)
    (readNine (Q (columnSum d L) L)) hOldModel
    hNew.1 hNew.2.1 hNew.2.2.1 hNew.2.2.2.1
  refine ⟨hWidth, ?_⟩
  simpa only [ThirtyOneSupport, readNine] using hFinal

#print axioms actual196_0001000_ten_eighth_thirty_one_support

end P196.Actual196NongrowthAdjacency.OuterElevenTenEighthThirtyOneSupport
