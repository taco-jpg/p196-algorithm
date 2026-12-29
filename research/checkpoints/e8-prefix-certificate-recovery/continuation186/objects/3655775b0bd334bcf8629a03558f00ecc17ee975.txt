import P196.NeutralNineCap.EightBulkLateTerminalBoundary
import P196.NeutralNineCap.EightBulkDoubleNineLateObstruction

namespace NeutralNineCap.EightBulkEighteenLateSixthExclusion

open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkDoubleNineLateObstruction

set_option autoImplicit false

/-
Source-only consumer of a pending actual-row provider.
The six-cell data, SAME returning witness, positive 304*k period, width bound,
phase11 carry and phase12 fifth-low equality are retained explicitly.
No terminal or exit condition is used before the phase21 range conclusion.
Finite state lists are exact projections of the frozen 3,328-assignment evidence;
The C14/s1 continuation reuses the public DoubleNine range theorem.
Six other saved seed graphs supply the lists; no second census is run.
Every listed transition is checked separately by kernel reduction when compiled.
This source has not yet been compiled or admitted.
-/

private theorem bit_cases (q : Nat) (hq : q ≤ 1) : q = 0 ∨ q = 1 := by
  omega

private def row6 (A : Nat → Nat → Nat) (u : Nat) : List Nat :=
  [A u 0, A u 1, A u 2, A u 3, A u 4, A u 5]

private def row5 (A : Nat → Nat → Nat) (u : Nat) : List Nat :=
  [A u 1, A u 2, A u 3, A u 4, A u 5]

private def row4 (A : Nat → Nat → Nat) (u : Nat) : List Nat :=
  [A u 2, A u 3, A u 4, A u 5]

private def row3 (A : Nat → Nat → Nat) (u : Nat) : List Nat :=
  [A u 3, A u 4, A u 5]

private def row2 (A : Nat → Nat → Nat) (u : Nat) : List Nat :=
  [A u 4, A u 5]

private def odd6 (v : List Nat) (q h : Nat) : List Nat :=
  let a0 := v.getD 0 0
  let a1 := v.getD 1 0
  let a2 := v.getD 2 0
  let a3 := v.getD 3 0
  let a4 := v.getD 4 0
  let a5 := v.getD 5 0
  let l0 := q
  let l1 := (a0 + l0) / 10
  let l2 := (a1 + l1) / 10
  let l3 := (a2 + l2) / 10
  let l4 := (a3 + l3) / 10
  let l5 := (a4 + l4) / 10
  let r6 := h
  let r5 := (a5 + r6) / 10
  let r4 := (a4 + r5) / 10
  let r3 := (a3 + r4) / 10
  let r2 := (a2 + r3) / 10
  let r1 := (a1 + r2) / 10
  [(a0 + l0) % 10 + (a0 + r1) % 10, (a1 + l1) % 10 + (a1 + r2) % 10, (a2 + l2) % 10 + (a2 + r3) % 10, (a3 + l3) % 10 + (a3 + r4) % 10, (a4 + l4) % 10 + (a4 + r5) % 10, (a5 + l5) % 10 + (a5 + r6) % 10]

private def even6After (v : List Nat) (q h : Nat) : List Nat :=
  let a0 := v.getD 0 0
  let a1 := v.getD 1 0
  let a2 := v.getD 2 0
  let a3 := v.getD 3 0
  let a4 := v.getD 4 0
  let a5 := v.getD 5 0
  let l1 := q
  let l2 := (a1 + l1) / 10
  let l3 := (a2 + l2) / 10
  let l4 := (a3 + l3) / 10
  let l5 := (a4 + l4) / 10
  let r6 := h
  let r5 := (a5 + r6) / 10
  let r4 := (a4 + r5) / 10
  let r3 := (a3 + r4) / 10
  let r2 := (a2 + r3) / 10
  let r1 := (a1 + r2) / 10
  [(a1 + l1) % 10 + (a0 + r1) % 10, (a2 + l2) % 10 + (a1 + r2) % 10, (a3 + l3) % 10 + (a2 + r3) % 10, (a4 + l4) % 10 + (a3 + r4) % 10, (a5 + l5) % 10 + (a4 + r5) % 10]

private def odd5 (v : List Nat) (q h : Nat) : List Nat :=
  let a0 := v.getD 0 0
  let a1 := v.getD 1 0
  let a2 := v.getD 2 0
  let a3 := v.getD 3 0
  let a4 := v.getD 4 0
  let l0 := q
  let l1 := (a0 + l0) / 10
  let l2 := (a1 + l1) / 10
  let l3 := (a2 + l2) / 10
  let l4 := (a3 + l3) / 10
  let r5 := h
  let r4 := (a4 + r5) / 10
  let r3 := (a3 + r4) / 10
  let r2 := (a2 + r3) / 10
  let r1 := (a1 + r2) / 10
  [(a0 + l0) % 10 + (a0 + r1) % 10, (a1 + l1) % 10 + (a1 + r2) % 10, (a2 + l2) % 10 + (a2 + r3) % 10, (a3 + l3) % 10 + (a3 + r4) % 10, (a4 + l4) % 10 + (a4 + r5) % 10]

private def even5 (v : List Nat) (q h : Nat) : List Nat :=
  let a0 := v.getD 0 0
  let a1 := v.getD 1 0
  let a2 := v.getD 2 0
  let a3 := v.getD 3 0
  let a4 := v.getD 4 0
  let l0 := q
  let l1 := (a0 + l0) / 10
  let l2 := (a1 + l1) / 10
  let l3 := (a2 + l2) / 10
  let l4 := (a3 + l3) / 10
  let r5 := h
  let r4 := (a4 + r5) / 10
  let r3 := (a3 + r4) / 10
  let r2 := (a2 + r3) / 10
  let r1 := (a1 + r2) / 10
  [(a1 + l1) % 10 + (a0 + r1) % 10, (a2 + l2) % 10 + (a1 + r2) % 10, (a3 + l3) % 10 + (a2 + r3) % 10, (a4 + l4) % 10 + (a3 + r4) % 10]

private def crop4 (v : List Nat) (q : Nat) : List Nat :=
  let a0 := v.getD 0 0
  let a1 := v.getD 1 0
  let a2 := v.getD 2 0
  let a3 := v.getD 3 0
  let l0 := q
  let l1 := (a0 + l0) / 10
  let l2 := (a1 + l1) / 10
  let l3 := (a2 + l2) / 10
  let l4 := (a3 + l3) / 10
  let r4 := 0
  let r3 := (a3 + r4) / 10
  let r2 := (a2 + r3) / 10
  let r1 := (a1 + r2) / 10
  [(a0 + l0) % 10 + (a0 + r1) % 10, (a1 + l1) % 10 + (a1 + r2) % 10, (a2 + l2) % 10 + (a2 + r3) % 10, (a3 + l3) % 10 + (a3 + r4) % 10, 10 + l4]

private def odd4 (v : List Nat) (q h : Nat) : List Nat :=
  let a0 := v.getD 0 0
  let a1 := v.getD 1 0
  let a2 := v.getD 2 0
  let a3 := v.getD 3 0
  let l0 := q
  let l1 := (a0 + l0) / 10
  let l2 := (a1 + l1) / 10
  let l3 := (a2 + l2) / 10
  let r4 := h
  let r3 := (a3 + r4) / 10
  let r2 := (a2 + r3) / 10
  let r1 := (a1 + r2) / 10
  [(a0 + l0) % 10 + (a0 + r1) % 10, (a1 + l1) % 10 + (a1 + r2) % 10, (a2 + l2) % 10 + (a2 + r3) % 10, (a3 + l3) % 10 + (a3 + r4) % 10]

private def even4 (v : List Nat) (q h : Nat) : List Nat :=
  let a0 := v.getD 0 0
  let a1 := v.getD 1 0
  let a2 := v.getD 2 0
  let a3 := v.getD 3 0
  let l0 := q
  let l1 := (a0 + l0) / 10
  let l2 := (a1 + l1) / 10
  let l3 := (a2 + l2) / 10
  let r4 := h
  let r3 := (a3 + r4) / 10
  let r2 := (a2 + r3) / 10
  let r1 := (a1 + r2) / 10
  [(a1 + l1) % 10 + (a0 + r1) % 10, (a2 + l2) % 10 + (a1 + r2) % 10, (a3 + l3) % 10 + (a2 + r3) % 10]

private def odd3 (v : List Nat) (q h : Nat) : List Nat :=
  let a0 := v.getD 0 0
  let a1 := v.getD 1 0
  let a2 := v.getD 2 0
  let l0 := q
  let l1 := (a0 + l0) / 10
  let l2 := (a1 + l1) / 10
  let r3 := h
  let r2 := (a2 + r3) / 10
  let r1 := (a1 + r2) / 10
  [(a0 + l0) % 10 + (a0 + r1) % 10, (a1 + l1) % 10 + (a1 + r2) % 10, (a2 + l2) % 10 + (a2 + r3) % 10]

private def even3 (v : List Nat) (q h : Nat) : List Nat :=
  let a0 := v.getD 0 0
  let a1 := v.getD 1 0
  let a2 := v.getD 2 0
  let l0 := q
  let l1 := (a0 + l0) / 10
  let l2 := (a1 + l1) / 10
  let r3 := h
  let r2 := (a2 + r3) / 10
  let r1 := (a1 + r2) / 10
  [(a1 + l1) % 10 + (a0 + r1) % 10, (a2 + l2) % 10 + (a1 + r2) % 10]

private def states12 : List (List Nat) :=
  [[2, 9, 13, 12, 4, 10],
   [3, 9, 13, 12, 4, 10],
   [4, 9, 13, 12, 4, 10],
   [6, 9, 13, 12, 4, 10],
   [7, 9, 13, 12, 4, 10],
   [8, 9, 13, 12, 4, 10]]

private def states13 : List (List Nat) :=
  [[12, 3, 7, 7, 5],
   [13, 3, 7, 7, 5],
   [14, 3, 7, 7, 5],
   [16, 3, 7, 7, 5],
   [17, 3, 7, 7, 5],
   [18, 3, 7, 7, 5]]

private def states14 : List (List Nat) :=
  [[4, 7, 14, 14, 10],
   [5, 7, 14, 14, 10],
   [6, 7, 14, 14, 10],
   [7, 7, 14, 14, 10],
   [8, 7, 14, 14, 10],
   [9, 7, 14, 14, 10],
   [12, 7, 14, 14, 10],
   [13, 7, 14, 14, 10],
   [14, 7, 14, 14, 10],
   [15, 7, 14, 14, 10],
   [16, 7, 14, 14, 10],
   [17, 7, 14, 14, 10]]

private def states15 : List (List Nat) :=
  [[11, 12, 10, 6],
   [12, 12, 10, 6],
   [13, 12, 10, 6],
   [14, 12, 10, 6],
   [15, 12, 10, 6],
   [16, 12, 10, 6],
   [17, 12, 10, 6],
   [10, 12, 10, 6]]

private def states16 : List (List Nat) :=
  [[3, 6, 1, 13, 10],
   [4, 6, 1, 13, 10],
   [5, 6, 1, 13, 10],
   [6, 6, 1, 13, 10],
   [7, 6, 1, 13, 10],
   [8, 6, 1, 13, 10],
   [9, 6, 1, 13, 10],
   [10, 6, 1, 13, 10],
   [11, 6, 1, 13, 10],
   [12, 6, 1, 13, 10],
   [13, 6, 1, 13, 10],
   [14, 6, 1, 13, 10],
   [15, 6, 1, 13, 10],
   [16, 6, 1, 13, 10],
   [1, 6, 1, 13, 10],
   [2, 6, 1, 13, 10]]

private def states17 : List (List Nat) :=
  [[9, 7, 5, 5],
   [10, 7, 5, 5],
   [11, 7, 5, 5],
   [12, 7, 5, 5],
   [13, 7, 5, 5],
   [14, 7, 5, 5],
   [15, 7, 5, 5],
   [16, 7, 5, 5],
   [7, 7, 5, 5],
   [8, 7, 5, 5]]

private def states18 : List (List Nat) :=
  [[18, 14, 10, 10],
   [9, 15, 10, 10],
   [0, 15, 10, 10],
   [1, 15, 10, 10],
   [2, 15, 10, 10],
   [3, 15, 10, 10],
   [4, 15, 10, 10],
   [5, 15, 10, 10],
   [6, 15, 10, 10],
   [7, 15, 10, 10],
   [8, 15, 10, 10],
   [10, 15, 10, 10],
   [11, 15, 10, 10],
   [12, 15, 10, 10],
   [13, 15, 10, 10],
   [14, 14, 10, 10],
   [15, 14, 10, 10],
   [16, 14, 10, 10],
   [17, 14, 10, 10]]

private def states19 : List (List Nat) :=
  [[14, 6, 2],
   [5, 7, 2],
   [6, 7, 2],
   [7, 7, 2],
   [8, 7, 2],
   [9, 7, 2],
   [10, 7, 2],
   [11, 7, 2],
   [12, 7, 2],
   [13, 7, 2],
   [14, 7, 2],
   [10, 6, 2],
   [11, 6, 2],
   [12, 6, 2],
   [13, 6, 2]]

private def states20 : List (List Nat) :=
  [[8, 13, 4],
   [9, 13, 4],
   [10, 14, 4],
   [11, 14, 4],
   [12, 14, 4],
   [13, 14, 4],
   [14, 14, 4],
   [15, 14, 4],
   [16, 14, 4],
   [17, 14, 4],
   [18, 14, 4],
   [9, 15, 4],
   [0, 15, 4],
   [1, 15, 4],
   [2, 15, 4],
   [3, 15, 4],
   [4, 15, 4],
   [5, 15, 4],
   [6, 15, 4],
   [7, 15, 4],
   [8, 15, 4],
   [0, 13, 4],
   [1, 13, 4],
   [2, 13, 4],
   [3, 13, 4],
   [4, 13, 4],
   [5, 13, 4],
   [6, 13, 4],
   [7, 13, 4]]

private def states21 : List (List Nat) :=
  [[12, 8],
   [3, 8],
   [4, 8],
   [6, 9],
   [7, 9],
   [8, 9],
   [9, 9],
   [10, 9],
   [11, 9],
   [12, 9],
   [13, 9],
   [14, 9],
   [5, 10],
   [6, 10],
   [7, 10],
   [8, 10],
   [9, 10],
   [10, 10],
   [11, 10],
   [12, 10],
   [13, 10],
   [14, 10],
   [5, 8],
   [6, 8],
   [7, 8],
   [8, 8],
   [9, 8],
   [10, 8],
   [11, 8]]

private theorem seed12_identity (C s : Nat) (hc : (C + s) / 10 = 1) :
    odd6 [C, 9, 6, 6, 2, 5] s 0 =
      [(C + s) % 10 + C % 10, 9, 13, 12, 4, 10] := by
  simp only [odd6, hc] <;> rfl

private theorem seed12_mem (C s : Nat) (hs : s ≤ 1)
    (hb : C = 11 ∨ C = 13 ∨ C = 14 ∨ (C = 12 ∧ s = 0))
    (hn : ¬ (C = 14 ∧ s = 1)) :
    [(C + s) % 10 + C % 10, 9, 13, 12, 4, 10] ∈ states12 := by
  rcases hb with h11 | h13 | h14 | ⟨h12, hzero⟩
  · subst C
    rcases bit_cases s hs with rfl | rfl <;> decide
  · subst C
    rcases bit_cases s hs with rfl | rfl <;> decide
  · subst C
    rcases bit_cases s hs with rfl | rfl
    · decide
    · exact False.elim (hn ⟨rfl, rfl⟩)
  · subst C
    subst s
    decide

private theorem actual_step11 (A L H : Nat → Nat → Nat)
    (tr : TailTrace A L H) :
    row6 A 12 = odd6 (row6 A 11) (L 11 0) 0 := by
  have o0 := tr.odd 11 (by decide) 0 (by decide)
  have o1 := tr.odd 11 (by decide) 1 (by decide)
  have o2 := tr.odd 11 (by decide) 2 (by decide)
  have o3 := tr.odd 11 (by decide) 3 (by decide)
  have o4 := tr.odd 11 (by decide) 4 (by decide)
  have o5 := tr.odd 11 (by decide) 5 (by decide)
  have l0 := tr.low 11 0 (by decide)
  have l1 := tr.low 11 1 (by decide)
  have l2 := tr.low 11 2 (by decide)
  have l3 := tr.low 11 3 (by decide)
  have l4 := tr.low 11 4 (by decide)
  have r1 := tr.high 11 1 (by decide)
  have r2 := tr.high 11 2 (by decide)
  have r3 := tr.high 11 3 (by decide)
  have r4 := tr.high 11 4 (by decide)
  have r5 := tr.high 11 5 (by decide)
  have hend := tr.high_end 11
  change H 11 6 = 0 at hend
  simp only [row6, odd6, o0, o1, o2, o3, o4, o5, l0, l1, l2, l3, l4, r1, r2, r3, r4, r5, hend] <;> rfl

private theorem actual_step12 (A L H : Nat → Nat → Nat)
    (tr : TailTrace A L H) :
    row5 A 13 = even6After (row6 A 12) (L 12 1) 1 := by
  have o1 := tr.even 12 (by decide) 1 (by decide) (by decide)
  have o2 := tr.even 12 (by decide) 2 (by decide) (by decide)
  have o3 := tr.even 12 (by decide) 3 (by decide) (by decide)
  have o4 := tr.even 12 (by decide) 4 (by decide) (by decide)
  have o5 := tr.even 12 (by decide) 5 (by decide) (by decide)
  have l1 := tr.low 12 1 (by decide)
  have l2 := tr.low 12 2 (by decide)
  have l3 := tr.low 12 3 (by decide)
  have l4 := tr.low 12 4 (by decide)
  have r1 := tr.high 12 1 (by decide)
  have r2 := tr.high 12 2 (by decide)
  have r3 := tr.high 12 3 (by decide)
  have r4 := tr.high 12 4 (by decide)
  have r5 := tr.high 12 5 (by decide)
  have hend := tr.high_end 12
  change H 12 6 = 1 at hend
  simp only [row5, row6, even6After, o1, o2, o3, o4, o5, l1, l2, l3, l4, r1, r2, r3, r4, r5, hend] <;> rfl

private theorem actual_step13 (A L H : Nat → Nat → Nat)
    (tr : TailTrace A L H) :
    row5 A 14 = odd5 (row5 A 13) (L 13 1) 0 := by
  have o1 := tr.odd 13 (by decide) 1 (by decide)
  have o2 := tr.odd 13 (by decide) 2 (by decide)
  have o3 := tr.odd 13 (by decide) 3 (by decide)
  have o4 := tr.odd 13 (by decide) 4 (by decide)
  have o5 := tr.odd 13 (by decide) 5 (by decide)
  have l1 := tr.low 13 1 (by decide)
  have l2 := tr.low 13 2 (by decide)
  have l3 := tr.low 13 3 (by decide)
  have l4 := tr.low 13 4 (by decide)
  have r2 := tr.high 13 2 (by decide)
  have r3 := tr.high 13 3 (by decide)
  have r4 := tr.high 13 4 (by decide)
  have r5 := tr.high 13 5 (by decide)
  have hend := tr.high_end 13
  change H 13 6 = 0 at hend
  simp only [row5, odd5, o1, o2, o3, o4, o5, l1, l2, l3, l4, r2, r3, r4, r5, hend] <;> rfl

private theorem actual_step14 (A L H : Nat → Nat → Nat)
    (tr : TailTrace A L H) :
    row4 A 15 = even5 (row5 A 14) (L 14 1) 0 := by
  have o2 := tr.even 14 (by decide) 2 (by decide) (by decide)
  have o3 := tr.even 14 (by decide) 3 (by decide) (by decide)
  have o4 := tr.even 14 (by decide) 4 (by decide) (by decide)
  have o5 := tr.even 14 (by decide) 5 (by decide) (by decide)
  have l1 := tr.low 14 1 (by decide)
  have l2 := tr.low 14 2 (by decide)
  have l3 := tr.low 14 3 (by decide)
  have l4 := tr.low 14 4 (by decide)
  have r2 := tr.high 14 2 (by decide)
  have r3 := tr.high 14 3 (by decide)
  have r4 := tr.high 14 4 (by decide)
  have r5 := tr.high 14 5 (by decide)
  have hend := tr.high_end 14
  change H 14 6 = 0 at hend
  simp only [row4, row5, even5, o2, o3, o4, o5, l1, l2, l3, l4, r2, r3, r4, r5, hend] <;> rfl

private theorem actual_step15 (A L H : Nat → Nat → Nat)
    (tr : TailTrace A L H) :
    row5 A 16 = crop4 (row4 A 15) (L 15 2) := by
  have o1 := tr.crop15 1 (by decide)
  have o2 := tr.crop15 2 (by decide)
  have o3 := tr.crop15 3 (by decide)
  have o4 := tr.crop15 4 (by decide)
  have o5 := tr.pad15
  have l2 := tr.low 15 2 (by decide)
  have l3 := tr.low 15 3 (by decide)
  have l4 := tr.low 15 4 (by decide)
  have l5 := tr.low 15 5 (by decide)
  have r3 := tr.high 15 3 (by decide)
  have r4 := tr.high 15 4 (by decide)
  have r5 := tr.high 15 5 (by decide)
  have hend := tr.high_end 15
  change H 15 6 = 0 at hend
  simp only [row5, row4, crop4, o1, o2, o3, o4, o5, l2, l3, l4, l5, r3, r4, r5, hend] <;> rfl

private theorem actual_step16 (A L H : Nat → Nat → Nat)
    (tr : TailTrace A L H) :
    row4 A 17 = even5 (row5 A 16) (L 16 1) 1 := by
  have o2 := tr.even 16 (by decide) 2 (by decide) (by decide)
  have o3 := tr.even 16 (by decide) 3 (by decide) (by decide)
  have o4 := tr.even 16 (by decide) 4 (by decide) (by decide)
  have o5 := tr.even 16 (by decide) 5 (by decide) (by decide)
  have l1 := tr.low 16 1 (by decide)
  have l2 := tr.low 16 2 (by decide)
  have l3 := tr.low 16 3 (by decide)
  have l4 := tr.low 16 4 (by decide)
  have r2 := tr.high 16 2 (by decide)
  have r3 := tr.high 16 3 (by decide)
  have r4 := tr.high 16 4 (by decide)
  have r5 := tr.high 16 5 (by decide)
  have hend := tr.high_end 16
  change H 16 6 = 1 at hend
  simp only [row4, row5, even5, o2, o3, o4, o5, l1, l2, l3, l4, r2, r3, r4, r5, hend] <;> rfl

private theorem actual_step17 (A L H : Nat → Nat → Nat)
    (tr : TailTrace A L H) :
    row4 A 18 = odd4 (row4 A 17) (L 17 2) 0 := by
  have o2 := tr.odd 17 (by decide) 2 (by decide)
  have o3 := tr.odd 17 (by decide) 3 (by decide)
  have o4 := tr.odd 17 (by decide) 4 (by decide)
  have o5 := tr.odd 17 (by decide) 5 (by decide)
  have l2 := tr.low 17 2 (by decide)
  have l3 := tr.low 17 3 (by decide)
  have l4 := tr.low 17 4 (by decide)
  have r3 := tr.high 17 3 (by decide)
  have r4 := tr.high 17 4 (by decide)
  have r5 := tr.high 17 5 (by decide)
  have hend := tr.high_end 17
  change H 17 6 = 0 at hend
  simp only [row4, odd4, o2, o3, o4, o5, l2, l3, l4, r3, r4, r5, hend] <;> rfl

private theorem actual_step18 (A L H : Nat → Nat → Nat)
    (tr : TailTrace A L H) :
    row3 A 19 = even4 (row4 A 18) (L 18 2) 0 := by
  have o3 := tr.even 18 (by decide) 3 (by decide) (by decide)
  have o4 := tr.even 18 (by decide) 4 (by decide) (by decide)
  have o5 := tr.even 18 (by decide) 5 (by decide) (by decide)
  have l2 := tr.low 18 2 (by decide)
  have l3 := tr.low 18 3 (by decide)
  have l4 := tr.low 18 4 (by decide)
  have r3 := tr.high 18 3 (by decide)
  have r4 := tr.high 18 4 (by decide)
  have r5 := tr.high 18 5 (by decide)
  have hend := tr.high_end 18
  change H 18 6 = 0 at hend
  simp only [row3, row4, even4, o3, o4, o5, l2, l3, l4, r3, r4, r5, hend] <;> rfl

private theorem actual_step19 (A L H : Nat → Nat → Nat)
    (tr : TailTrace A L H) :
    row3 A 20 = odd3 (row3 A 19) (L 19 3) 0 := by
  have o3 := tr.odd 19 (by decide) 3 (by decide)
  have o4 := tr.odd 19 (by decide) 4 (by decide)
  have o5 := tr.odd 19 (by decide) 5 (by decide)
  have l3 := tr.low 19 3 (by decide)
  have l4 := tr.low 19 4 (by decide)
  have r4 := tr.high 19 4 (by decide)
  have r5 := tr.high 19 5 (by decide)
  have hend := tr.high_end 19
  change H 19 6 = 0 at hend
  simp only [row3, odd3, o3, o4, o5, l3, l4, r4, r5, hend] <;> rfl

private theorem actual_step20 (A L H : Nat → Nat → Nat)
    (tr : TailTrace A L H) :
    row2 A 21 = even3 (row3 A 20) (L 20 3) 1 := by
  have o4 := tr.even 20 (by decide) 4 (by decide) (by decide)
  have o5 := tr.even 20 (by decide) 5 (by decide) (by decide)
  have l3 := tr.low 20 3 (by decide)
  have l4 := tr.low 20 4 (by decide)
  have r4 := tr.high 20 4 (by decide)
  have r5 := tr.high 20 5 (by decide)
  have hend := tr.high_end 20
  change H 20 6 = 1 at hend
  simp only [row2, row3, even3, o4, o5, l3, l4, r4, r5, hend] <;> rfl

private theorem closed_step12 (v : List Nat)
    (hv : v ∈ states12) :
    even6After v 0 1 ∈ states13 := by
  simp only [states12, List.mem_cons, List.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem closed_step13 (v : List Nat) (q : Nat) (hq : q ≤ 1)
    (hv : v ∈ states13) :
    odd5 v q 0 ∈ states14 := by
  simp only [states13, List.mem_cons, List.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases bit_cases q hq with rfl | rfl <;> decide

private theorem closed_step14 (v : List Nat) (q : Nat) (hq : q ≤ 1)
    (hv : v ∈ states14) :
    even5 v q 0 ∈ states15 := by
  simp only [states14, List.mem_cons, List.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases bit_cases q hq with rfl | rfl <;> decide

private theorem closed_step15 (v : List Nat) (q : Nat) (hq : q ≤ 1)
    (hv : v ∈ states15) :
    crop4 v q ∈ states16 := by
  simp only [states15, List.mem_cons, List.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases bit_cases q hq with rfl | rfl <;> decide

private theorem closed_step16 (v : List Nat) (q : Nat) (hq : q ≤ 1)
    (hv : v ∈ states16) :
    even5 v q 1 ∈ states17 := by
  simp only [states16, List.mem_cons, List.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases bit_cases q hq with rfl | rfl <;> decide

private theorem closed_step17 (v : List Nat) (q : Nat) (hq : q ≤ 1)
    (hv : v ∈ states17) :
    odd4 v q 0 ∈ states18 := by
  simp only [states17, List.mem_cons, List.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases bit_cases q hq with rfl | rfl <;> decide

private theorem closed_step18 (v : List Nat) (q : Nat) (hq : q ≤ 1)
    (hv : v ∈ states18) :
    even4 v q 0 ∈ states19 := by
  simp only [states18, List.mem_cons, List.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases bit_cases q hq with rfl | rfl <;> decide

private theorem closed_step19 (v : List Nat) (q : Nat) (hq : q ≤ 1)
    (hv : v ∈ states19) :
    odd3 v q 0 ∈ states20 := by
  simp only [states19, List.mem_cons, List.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases bit_cases q hq with rfl | rfl <;> decide

private theorem closed_step20 (v : List Nat) (q : Nat) (hq : q ≤ 1)
    (hv : v ∈ states20) :
    even3 v q 1 ∈ states21 := by
  simp only [states20, List.mem_cons, List.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases bit_cases q hq with rfl | rfl <;> decide

private theorem final_range (v : List Nat) (hv : v ∈ states21) :
    8 ≤ v.getD 1 0 ∧ v.getD 1 0 ≤ 10 := by
  simp only [states21, List.mem_cons, List.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem abstract_range (A L H : Nat → Nat → Nat)
    (tr : TailTrace A L H) (C : Nat)
    (hrow : row6 A 11 = [C, 9, 6, 6, 2, 5])
    (hcarry : (C + L 11 0) / 10 = 1)
    (hnext : L 12 1 = 0)
    (hbad : C = 11 ∨ C = 13 ∨ C = 14 ∨ (C = 12 ∧ L 11 0 = 0)) :
    8 ≤ A 21 5 ∧ A 21 5 ≤ 10 := by
  by_cases hspecial : C = 14 ∧ L 11 0 = 1
  · rcases hspecial with ⟨h14, hlow⟩
    have h13 : row5 A 13 = [9, 3, 7, 7, 5] := by
      rw [actual_step12 A L H tr, hnext, actual_step11 A L H tr, hrow, h14, hlow] <;> rfl
    have p0 : A 13 1 = 9 :=
      congrArg (fun v : List Nat => v.getD 0 0) h13
    have p1 : A 13 2 = 3 :=
      congrArg (fun v : List Nat => v.getD 1 0) h13
    have p2 : A 13 3 = 7 :=
      congrArg (fun v : List Nat => v.getD 2 0) h13
    have p3 : A 13 4 = 7 :=
      congrArg (fun v : List Nat => v.getD 3 0) h13
    have p4 : A 13 5 = 5 :=
      congrArg (fun v : List Nat => v.getD 4 0) h13
    exact phase_thirteen_nine_to_twenty_one_range A L H tr ⟨p0, p1, p2, p3, p4⟩
  · have m12 : row6 A 12 ∈ states12 := by
      rw [actual_step11 A L H tr, hrow, seed12_identity C (L 11 0) hcarry]
      exact seed12_mem C (L 11 0) (tr.low_bound 11 0) hbad hspecial
    have m13 : row5 A 13 ∈ states13 := by
      rw [actual_step12 A L H tr, hnext]
      exact closed_step12 (row6 A 12) m12
    have m14 : row5 A 14 ∈ states14 := by
      rw [actual_step13 A L H tr]
      exact closed_step13 (row5 A 13) (L 13 1) (tr.low_bound 13 1) m13
    have m15 : row4 A 15 ∈ states15 := by
      rw [actual_step14 A L H tr]
      exact closed_step14 (row5 A 14) (L 14 1) (tr.low_bound 14 1) m14
    have m16 : row5 A 16 ∈ states16 := by
      rw [actual_step15 A L H tr]
      exact closed_step15 (row4 A 15) (L 15 2) (tr.low_bound 15 2) m15
    have m17 : row4 A 17 ∈ states17 := by
      rw [actual_step16 A L H tr]
      exact closed_step16 (row5 A 16) (L 16 1) (tr.low_bound 16 1) m16
    have m18 : row4 A 18 ∈ states18 := by
      rw [actual_step17 A L H tr]
      exact closed_step17 (row4 A 17) (L 17 2) (tr.low_bound 17 2) m17
    have m19 : row3 A 19 ∈ states19 := by
      rw [actual_step18 A L H tr]
      exact closed_step18 (row4 A 18) (L 18 2) (tr.low_bound 18 2) m18
    have m20 : row3 A 20 ∈ states20 := by
      rw [actual_step19 A L H tr]
      exact closed_step19 (row3 A 19) (L 19 3) (tr.low_bound 19 3) m19
    have m21 : row2 A 21 ∈ states21 := by
      rw [actual_step20 A L H tr]
      exact closed_step20 (row3 A 20) (L 20 3) (tr.low_bound 20 3) m20
    simpa only [row2] using final_range (row2 A 21) m21

theorem returning_phase_eleven_sixth_excluded_values_range
    (k : Nat) (R : Nat → List Nat) (hk : 0 < k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6 ≤ (R 0).length) (C : Nat)
    (hC : capCell k R 11 6 = C)
    (h9 : capCell k R 11 5 = 9)
    (h6a : capCell k R 11 4 = 6)
    (h6b : capCell k R 11 3 = 6)
    (h2 : capCell k R 11 2 = 2)
    (h5 : capCell k R 11 1 = 5)
    (hcarry : (C + tailLow k R 11 0) / 10 = 1)
    (hnext : tailLow k R 12 1 = 0)
    (hbad : C = 11 ∨ C = 13 ∨ C = 14 ∨
      (C = 12 ∧ tailLow k R 11 0 = 0)) :
    8 ≤ capCell k R 21 1 ∧ capCell k R 21 1 ≤ 10 := by
  have c0 : tailCell k R 11 0 = C :=
    (actual_tail_cap k R hw 11 0 (by decide)).trans hC
  have c1 : tailCell k R 11 1 = 9 :=
    (actual_tail_cap k R hw 11 1 (by decide)).trans h9
  have c2 : tailCell k R 11 2 = 6 :=
    (actual_tail_cap k R hw 11 2 (by decide)).trans h6a
  have c3 : tailCell k R 11 3 = 6 :=
    (actual_tail_cap k R hw 11 3 (by decide)).trans h6b
  have c4 : tailCell k R 11 4 = 2 :=
    (actual_tail_cap k R hw 11 4 (by decide)).trans h2
  have c5 : tailCell k R 11 5 = 5 :=
    (actual_tail_cap k R hw 11 5 (by decide)).trans h5
  have hrow : row6 (tailCell k R) 11 = [C, 9, 6, 6, 2, 5] := by
    simp only [row6, c0, c1, c2, c3, c4, c5]
  have hh := abstract_range (tailCell k R) (tailLow k R) (tailHigh k R)
    (actual_tail_trace k R hk h hw) C hrow hcarry hnext hbad
  have last : tailCell k R 21 5 = capCell k R 21 1 :=
    actual_tail_cap k R hw 21 5 (by decide)
  simpa only [last] using hh

theorem returning_phase_eleven_sixth_excluded_values_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0 < k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6 ≤ (R 0).length) (C : Nat)
    (hC : capCell k R 11 6 = C)
    (h9 : capCell k R 11 5 = 9)
    (h6a : capCell k R 11 4 = 6)
    (h6b : capCell k R 11 3 = 6)
    (h2 : capCell k R 11 2 = 2)
    (h5 : capCell k R 11 1 = 5)
    (hcarry : (C + tailLow k R 11 0) / 10 = 1)
    (hnext : tailLow k R 12 1 = 0)
    (hbad : C = 11 ∨ C = 13 ∨ C = 14 ∨
      (C = 12 ∧ tailLow k R 11 0 = 0)) : False := by
  have hh := returning_phase_eleven_sixth_excluded_values_range k R hk h hw C
    hC h9 h6a h6b h2 h5 hcarry hnext hbad
  exact returning_phase_twenty_one_last_eight_to_ten_impossible k R hk h hw hh.1 hh.2

end NeutralNineCap.EightBulkEighteenLateSixthExclusion
