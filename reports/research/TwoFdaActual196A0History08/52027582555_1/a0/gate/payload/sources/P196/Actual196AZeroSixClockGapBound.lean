import P196.Actual196AZeroEarlierClock

/-!
# A bounded nine run from the genuine six-row earlier clock

The two consecutive overflowing ancestors and four same-width ancestors
are the exact canonical predecessors supplied by EarlierClock.
A finite local carry certificate below follows those same rows.
It rules out nine consecutive coefficient nines followed by either9 or16
after the leading16.

The actual late A0 corollary is m <= 6. It does not exclude the remaining
small gaps, the B alternative, or prove the decimal196 conjecture.
Every source remains strict-pending until the separate hosted audit.
-/

namespace Actual196AZeroSixClockGapBound

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open Actual196AZeroEarlierClock

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Physical carry frame before one common low-index column. The first
two rows use the delayed reflected alignment of overflow; the final
four rows use the ordinary mirrored alignment. -/
structure Frame where
  wPrev : Nat
  wLow : Nat
  wHigh : Nat
  uPrev : Nat
  uLow : Nat
  uHigh : Nat
  l4 : Nat
  h4 : Nat
  l3 : Nat
  h3 : Nat
  l2 : Nat
  h2 : Nat
  l1 : Nat
  h1 : Nat
  deriving DecidableEq

/-- One exact local emission with finite external choices. The source
coefficient x is eventually instantiated by the same oldest word.
Each bit is instantiated by its actual reflected carry. -/
def step (wanted : Nat) (s : Frame) (x bw bu z4 z3 z2 z1 : Nat) : Option Frame :=
  let u := (x + s.wLow) % 10 + (s.wPrev + bw) % 10
  let v4 := (u + s.uLow) % 10 + (s.uPrev + bu) % 10
  let v3 := (v4 + s.l4) % 10 + (v4 + z4) % 10
  let v2 := (v3 + s.l3) % 10 + (v3 + z3) % 10
  let v1 := (v2 + s.l2) % 10 + (v2 + z2) % 10
  let p := (v1 + s.l1) % 10 + (v1 + z1) % 10
  if s.wHigh = (s.wPrev + bw) / 10 ∧
      (bw = x / 10 ∨ bw = (x + 1) / 10) ∧
      s.uHigh = (s.uPrev + bu) / 10 ∧
      (bu = u / 10 ∨ bu = (u + 1) / 10) ∧
      u ≤ 18 ∧ v4 ≤ 18 ∧
      s.h4 = (v4 + z4) / 10 ∧
      s.h3 = (v3 + z3) / 10 ∧
      s.h2 = (v2 + z2) / 10 ∧
      s.h1 = (v1 + z1) / 10 ∧ p = wanted
  then some ⟨x,(x+s.wLow)/10,bw,u,(u+s.uLow)/10,bu,
    (v4+s.l4)/10,z4,(v3+s.l3)/10,z3,
    (v2+s.l2)/10,z2,(v1+s.l1)/10,z1⟩
  else none

def Next (wanted : Nat) (s t : Frame) : Prop :=
  ∃ x : Fin 19, ∃ bw bu z4 z3 z2 z1 : Fin 2,
    step wanted s x.val bw.val bu.val z4.val z3.val z2.val z1.val = some t

def Certificate (wanted : Nat) (s : Frame) (next : List Frame) : Prop :=
  ∀ x : Fin 19, ∀ bw bu z4 z3 z2 z1 : Fin 2,
    match step wanted s x.val bw.val bu.val z4.val z3.val z2.val z1.val with
    | none => True
    | some t => t ∈ next

local instance certificateDecidable (wanted : Nat) (s : Frame)
    (next : List Frame) : Decidable (Certificate wanted s next) := by
  unfold Certificate
  refine @Nat.decidableForallFin 19 _ (fun x => ?_)
  refine @Nat.decidableForallFin 2 _ (fun bw => ?_)
  refine @Nat.decidableForallFin 2 _ (fun bu => ?_)
  refine @Nat.decidableForallFin 2 _ (fun z4 => ?_)
  refine @Nat.decidableForallFin 2 _ (fun z3 => ?_)
  refine @Nat.decidableForallFin 2 _ (fun z2 => ?_)
  refine @Nat.decidableForallFin 2 _ (fun z1 => ?_)
  cases step wanted s x.val bw.val bu.val z4.val z3.val z2.val z1.val <;>
    infer_instance

attribute [local irreducible] Certificate

def initial : Frame := ⟨9,0,1,10,1,1,0,0,0,0,0,0,0,0⟩

def level : Nat → List Frame
  | 0 => [⟨9,0,1,10,1,1,0,0,0,0,0,0,0,0⟩]
  | 1 => [⟨9,0,1,9,1,0,0,1,0,0,0,0,0,1⟩]
  | 2 => [⟨11,1,1,1,0,0,1,1,0,1,0,0,1,1⟩,
    ⟨11,1,1,1,0,0,1,0,0,0,0,1,0,1⟩]
  | 3 => [⟨0,0,0,2,0,0,0,1,0,1,1,0,1,1⟩,
    ⟨0,0,0,2,0,0,0,0,0,0,1,1,0,1⟩,
    ⟨9,1,1,2,0,0,0,1,0,1,1,0,1,1⟩,
    ⟨9,1,1,2,0,0,0,0,0,0,1,1,0,1⟩,
    ⟨18,1,1,11,1,1,0,1,0,1,1,0,1,1⟩,
    ⟨18,1,1,11,1,1,0,0,0,0,1,1,0,1⟩]
  | 4 => [⟨1,0,0,1,0,0,0,1,0,0,1,0,0,1⟩,
    ⟨2,0,0,2,0,0,0,0,0,0,1,1,1,1⟩,
    ⟨9,0,1,10,1,1,0,1,0,0,1,0,0,1⟩,
    ⟨10,1,1,1,0,0,0,1,0,0,1,0,0,1⟩,
    ⟨11,1,1,2,0,0,0,0,0,0,1,1,1,1⟩,
    ⟨1,0,0,10,1,1,0,1,0,0,1,0,0,1⟩,
    ⟨2,0,0,11,1,1,0,0,0,0,1,1,1,1⟩,
    ⟨10,1,1,10,1,1,0,1,0,0,1,0,0,1⟩,
    ⟨11,1,1,11,1,1,0,0,0,0,1,1,1,1⟩]
  | 5 => [⟨8,0,0,9,0,1,1,0,0,0,0,0,0,1⟩,
    ⟨8,0,0,9,0,1,1,1,0,0,0,1,1,1⟩,
    ⟨17,1,1,9,0,1,1,0,0,0,0,0,0,1⟩,
    ⟨17,1,1,9,0,1,1,1,0,0,0,1,1,1⟩,
    ⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩,
    ⟨9,0,0,11,1,1,0,0,0,0,1,1,1,0⟩,
    ⟨18,1,1,11,1,1,0,0,0,0,1,1,1,0⟩,
    ⟨9,1,1,2,0,0,0,0,0,0,1,1,1,0⟩]
  | 6 => [⟨2,0,0,10,1,1,0,1,0,0,0,1,0,1⟩,
    ⟨3,0,0,11,1,1,0,0,0,1,0,0,1,1⟩,
    ⟨11,1,1,10,1,1,0,1,0,0,0,1,0,1⟩,
    ⟨12,1,1,11,1,1,0,0,0,1,0,0,1,1⟩,
    ⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩,
    ⟨1,0,0,1,0,0,0,1,0,0,1,0,1,0⟩,
    ⟨9,0,1,10,1,1,0,1,0,0,1,0,1,0⟩,
    ⟨10,1,1,1,0,0,0,1,0,0,1,0,1,0⟩,
    ⟨0,0,0,9,1,1,0,1,0,1,1,1,0,0⟩,
    ⟨1,0,0,10,1,1,0,1,0,0,1,0,1,0⟩,
    ⟨9,1,1,9,1,1,0,1,0,1,1,1,0,0⟩,
    ⟨10,1,1,10,1,1,0,1,0,0,1,0,1,0⟩,
    ⟨9,1,1,0,0,0,0,1,0,1,1,1,0,0⟩]
  | 7 => [⟨1,0,0,4,0,0,0,1,1,1,0,0,1,0⟩,
    ⟨9,0,1,13,1,1,0,1,1,1,0,0,1,0⟩,
    ⟨10,1,1,4,0,0,0,1,1,1,0,0,1,0⟩,
    ⟨8,0,0,9,0,0,1,0,0,1,0,1,0,0⟩,
    ⟨8,0,0,9,0,1,1,0,0,0,0,0,1,0⟩,
    ⟨17,1,1,9,0,0,1,0,0,1,0,1,0,0⟩,
    ⟨17,1,1,9,0,1,1,0,0,0,0,0,1,0⟩]
  | 8 => [⟨2,0,0,10,1,1,0,0,0,0,0,0,0,0⟩,
    ⟨2,0,0,10,1,1,0,1,0,0,0,1,1,0⟩,
    ⟨11,1,1,10,1,1,0,0,0,0,0,0,0,0⟩,
    ⟨11,1,1,10,1,1,0,1,0,0,0,1,1,0⟩]
  | 9 => [⟨7,0,0,9,1,0,0,1,0,0,0,0,0,1⟩,
    ⟨16,1,1,9,1,0,0,1,0,0,0,0,0,1⟩]
  | _ => []

/- These 53 closed certificates cover every x in Fin19 and every
six-tuple in Fin2. They are kernel decisions.
The independent data audit also evaluates the direct digit formulas
and the separate balance formulas over all 64,448 assignments. -/
private theorem row_0_0 :
    Certificate 9 (⟨9,0,1,10,1,1,0,0,0,0,0,0,0,0⟩) (level 1) := by
  decide +kernel

private theorem row_1_0 :
    Certificate 9 (⟨9,0,1,9,1,0,0,1,0,0,0,0,0,1⟩) (level 2) := by
  decide +kernel

private theorem row_2_0 :
    Certificate 9 (⟨11,1,1,1,0,0,1,1,0,1,0,0,1,1⟩) (level 3) := by
  decide +kernel

private theorem row_2_1 :
    Certificate 9 (⟨11,1,1,1,0,0,1,0,0,0,0,1,0,1⟩) (level 3) := by
  decide +kernel

private theorem row_3_0 :
    Certificate 9 (⟨0,0,0,2,0,0,0,1,0,1,1,0,1,1⟩) (level 4) := by
  decide +kernel

private theorem row_3_1 :
    Certificate 9 (⟨0,0,0,2,0,0,0,0,0,0,1,1,0,1⟩) (level 4) := by
  decide +kernel

private theorem row_3_2 :
    Certificate 9 (⟨9,1,1,2,0,0,0,1,0,1,1,0,1,1⟩) (level 4) := by
  decide +kernel

private theorem row_3_3 :
    Certificate 9 (⟨9,1,1,2,0,0,0,0,0,0,1,1,0,1⟩) (level 4) := by
  decide +kernel

private theorem row_3_4 :
    Certificate 9 (⟨18,1,1,11,1,1,0,1,0,1,1,0,1,1⟩) (level 4) := by
  decide +kernel

private theorem row_3_5 :
    Certificate 9 (⟨18,1,1,11,1,1,0,0,0,0,1,1,0,1⟩) (level 4) := by
  decide +kernel

private theorem row_4_0 :
    Certificate 9 (⟨1,0,0,1,0,0,0,1,0,0,1,0,0,1⟩) (level 5) := by
  decide +kernel

private theorem row_4_1 :
    Certificate 9 (⟨2,0,0,2,0,0,0,0,0,0,1,1,1,1⟩) (level 5) := by
  decide +kernel

private theorem row_4_2 :
    Certificate 9 (⟨9,0,1,10,1,1,0,1,0,0,1,0,0,1⟩) (level 5) := by
  decide +kernel

private theorem row_4_3 :
    Certificate 9 (⟨10,1,1,1,0,0,0,1,0,0,1,0,0,1⟩) (level 5) := by
  decide +kernel

private theorem row_4_4 :
    Certificate 9 (⟨11,1,1,2,0,0,0,0,0,0,1,1,1,1⟩) (level 5) := by
  decide +kernel

private theorem row_4_5 :
    Certificate 9 (⟨1,0,0,10,1,1,0,1,0,0,1,0,0,1⟩) (level 5) := by
  decide +kernel

private theorem row_4_6 :
    Certificate 9 (⟨2,0,0,11,1,1,0,0,0,0,1,1,1,1⟩) (level 5) := by
  decide +kernel

private theorem row_4_7 :
    Certificate 9 (⟨10,1,1,10,1,1,0,1,0,0,1,0,0,1⟩) (level 5) := by
  decide +kernel

private theorem row_4_8 :
    Certificate 9 (⟨11,1,1,11,1,1,0,0,0,0,1,1,1,1⟩) (level 5) := by
  decide +kernel

private theorem row_5_0 :
    Certificate 9 (⟨8,0,0,9,0,1,1,0,0,0,0,0,0,1⟩) (level 6) := by
  decide +kernel

private theorem row_5_1 :
    Certificate 9 (⟨8,0,0,9,0,1,1,1,0,0,0,1,1,1⟩) (level 6) := by
  decide +kernel

private theorem row_5_2 :
    Certificate 9 (⟨17,1,1,9,0,1,1,0,0,0,0,0,0,1⟩) (level 6) := by
  decide +kernel

private theorem row_5_3 :
    Certificate 9 (⟨17,1,1,9,0,1,1,1,0,0,0,1,1,1⟩) (level 6) := by
  decide +kernel

private theorem row_5_4 :
    Certificate 9 (⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩) (level 6) := by
  decide +kernel

private theorem row_5_5 :
    Certificate 9 (⟨9,0,0,11,1,1,0,0,0,0,1,1,1,0⟩) (level 6) := by
  decide +kernel

private theorem row_5_6 :
    Certificate 9 (⟨18,1,1,11,1,1,0,0,0,0,1,1,1,0⟩) (level 6) := by
  decide +kernel

private theorem row_5_7 :
    Certificate 9 (⟨9,1,1,2,0,0,0,0,0,0,1,1,1,0⟩) (level 6) := by
  decide +kernel

private theorem row_6_0 :
    Certificate 9 (⟨2,0,0,10,1,1,0,1,0,0,0,1,0,1⟩) (level 7) := by
  decide +kernel

private theorem row_6_1 :
    Certificate 9 (⟨3,0,0,11,1,1,0,0,0,1,0,0,1,1⟩) (level 7) := by
  decide +kernel

private theorem row_6_2 :
    Certificate 9 (⟨11,1,1,10,1,1,0,1,0,0,0,1,0,1⟩) (level 7) := by
  decide +kernel

private theorem row_6_3 :
    Certificate 9 (⟨12,1,1,11,1,1,0,0,0,1,0,0,1,1⟩) (level 7) := by
  decide +kernel

private theorem row_6_4 :
    Certificate 9 (⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩) (level 7) := by
  decide +kernel

private theorem row_6_5 :
    Certificate 9 (⟨1,0,0,1,0,0,0,1,0,0,1,0,1,0⟩) (level 7) := by
  decide +kernel

private theorem row_6_6 :
    Certificate 9 (⟨9,0,1,10,1,1,0,1,0,0,1,0,1,0⟩) (level 7) := by
  decide +kernel

private theorem row_6_7 :
    Certificate 9 (⟨10,1,1,1,0,0,0,1,0,0,1,0,1,0⟩) (level 7) := by
  decide +kernel

private theorem row_6_8 :
    Certificate 9 (⟨0,0,0,9,1,1,0,1,0,1,1,1,0,0⟩) (level 7) := by
  decide +kernel

private theorem row_6_9 :
    Certificate 9 (⟨1,0,0,10,1,1,0,1,0,0,1,0,1,0⟩) (level 7) := by
  decide +kernel

private theorem row_6_10 :
    Certificate 9 (⟨9,1,1,9,1,1,0,1,0,1,1,1,0,0⟩) (level 7) := by
  decide +kernel

private theorem row_6_11 :
    Certificate 9 (⟨10,1,1,10,1,1,0,1,0,0,1,0,1,0⟩) (level 7) := by
  decide +kernel

private theorem row_6_12 :
    Certificate 9 (⟨9,1,1,0,0,0,0,1,0,1,1,1,0,0⟩) (level 7) := by
  decide +kernel

private theorem row_7_0 :
    Certificate 9 (⟨1,0,0,4,0,0,0,1,1,1,0,0,1,0⟩) (level 8) := by
  decide +kernel

private theorem row_7_1 :
    Certificate 9 (⟨9,0,1,13,1,1,0,1,1,1,0,0,1,0⟩) (level 8) := by
  decide +kernel

private theorem row_7_2 :
    Certificate 9 (⟨10,1,1,4,0,0,0,1,1,1,0,0,1,0⟩) (level 8) := by
  decide +kernel

private theorem row_7_3 :
    Certificate 9 (⟨8,0,0,9,0,0,1,0,0,1,0,1,0,0⟩) (level 8) := by
  decide +kernel

private theorem row_7_4 :
    Certificate 9 (⟨8,0,0,9,0,1,1,0,0,0,0,0,1,0⟩) (level 8) := by
  decide +kernel

private theorem row_7_5 :
    Certificate 9 (⟨17,1,1,9,0,0,1,0,0,1,0,1,0,0⟩) (level 8) := by
  decide +kernel

private theorem row_7_6 :
    Certificate 9 (⟨17,1,1,9,0,1,1,0,0,0,0,0,1,0⟩) (level 8) := by
  decide +kernel

private theorem row_8_0 :
    Certificate 9 (⟨2,0,0,10,1,1,0,0,0,0,0,0,0,0⟩) (level 9) := by
  decide +kernel

private theorem row_8_1 :
    Certificate 9 (⟨2,0,0,10,1,1,0,1,0,0,0,1,1,0⟩) (level 9) := by
  decide +kernel

private theorem row_8_2 :
    Certificate 9 (⟨11,1,1,10,1,1,0,0,0,0,0,0,0,0⟩) (level 9) := by
  decide +kernel

private theorem row_8_3 :
    Certificate 9 (⟨11,1,1,10,1,1,0,1,0,0,0,1,1,0⟩) (level 9) := by
  decide +kernel

private theorem row_9_0 :
    Certificate 9 (⟨7,0,0,9,1,0,0,1,0,0,0,0,0,1⟩) (level 10) := by
  decide +kernel

private theorem row_9_1 :
    Certificate 9 (⟨16,1,1,9,1,0,0,1,0,0,0,0,0,1⟩) (level 10) := by
  decide +kernel

private theorem level_step (n : Nat) (hn : n < 10) (s : Frame)
    (hs : s ∈ level n) : Certificate 9 s (level (n + 1)) := by
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact row_0_0
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact row_1_0
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact row_2_0
    · exact row_2_1
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_3_0
    · exact row_3_1
    · exact row_3_2
    · exact row_3_3
    · exact row_3_4
    · exact row_3_5
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_4_0
    · exact row_4_1
    · exact row_4_2
    · exact row_4_3
    · exact row_4_4
    · exact row_4_5
    · exact row_4_6
    · exact row_4_7
    · exact row_4_8
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_5_0
    · exact row_5_1
    · exact row_5_2
    · exact row_5_3
    · exact row_5_4
    · exact row_5_5
    · exact row_5_6
    · exact row_5_7
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_6_0
    · exact row_6_1
    · exact row_6_2
    · exact row_6_3
    · exact row_6_4
    · exact row_6_5
    · exact row_6_6
    · exact row_6_7
    · exact row_6_8
    · exact row_6_9
    · exact row_6_10
    · exact row_6_11
    · exact row_6_12
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_7_0
    · exact row_7_1
    · exact row_7_2
    · exact row_7_3
    · exact row_7_4
    · exact row_7_5
    · exact row_7_6
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact row_8_0
    · exact row_8_1
    · exact row_8_2
    · exact row_8_3
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact row_9_0
    · exact row_9_1

attribute [local semireducible] Certificate

private theorem next_mem (n : Nat) (hn : n < 10) (s t : Frame)
    (hs : s ∈ level n) (hst : Next 9 s t) : t ∈ level (n + 1) := by
  obtain ⟨x,bw,bu,z4,z3,z2,z1,hstep⟩ := hst
  have h := level_step n hn s hs x bw bu z4 z3 z2 z1
  rw [hstep] at h
  exact h

attribute [local irreducible] Certificate

private theorem return_row_0 :
    Certificate 16 (⟨7,0,0,9,1,0,0,1,0,0,0,0,0,1⟩) [] := by
  decide +kernel

private theorem return_row_1 :
    Certificate 16 (⟨16,1,1,9,1,0,0,1,0,0,0,0,0,1⟩) [] := by
  decide +kernel

private theorem no_return_certificate (s : Frame) (hs : s ∈ level 9) :
    Certificate 16 s [] := by
  simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact return_row_0
  · exact return_row_1

attribute [local semireducible] Certificate

private theorem no_tenth_step (f : Nat → Frame)
    (h0 : f 0 = initial)
    (hnext : ∀ n, n < 9 → Next 9 (f n) (f (n+1)))
    (htail : Next 9 (f 9) (f 10) ∨ Next 16 (f 9) (f 10)) :
    False := by
  have hmem : ∀ n, n ≤ 9 → f n ∈ level n := by
    intro n
    induction n with
    | zero =>
        intro _hn
        rw [h0]
        decide +kernel
    | succ n ih =>
        intro hn
        exact next_mem n (by omega) (f n) (f (n+1))
          (ih (by omega)) (hnext n (by omega))
  rcases htail with h9 | h16
  · have hbad := next_mem 9 (by decide) (f 9) (f 10)
      (hmem 9 (by decide)) h9
    simp only [level,List.not_mem_nil] at hbad
  · obtain ⟨x,bw,bu,z4,z3,z2,z1,hstep⟩ := h16
    have hbad := no_return_certificate (f 9) (hmem 9 (by decide))
      x bw bu z4 z3 z2 z1
    rw [hstep] at hbad
    exact List.not_mem_nil hbad

/-- The complete six-row physical history used by the local certificate.
Every row is the same folded column function throughout the statement. -/
structure SixRows (L : Nat) (p v1 v2 v3 v4 u w : Nat → Nat) : Prop where
  width : 13 ≤ L
  aw : Admissible (L - 2) w
  au : Admissible (L - 1) u
  a4 : Admissible L v4
  a3 : Admissible L v3
  a2 : Admissible L v2
  a1 : Admissible L v1
  cw : carry w (L - 2) = 1
  cu : carry u (L - 1) = 1
  c4 : carry v4 L = 0
  c3 : carry v3 L = 0
  c2 : carry v2 L = 0
  c1 : carry v1 L = 0
  hw : w 0 = 9
  hu : u 0 = 10
  h4 : v4 0 = 1
  h3 : v3 0 = 2
  h2 : v2 0 = 4
  h1 : v1 0 = 8
  hp : p 0 = 16
  wu : ∀ i, i < L - 1 → nextColumns w (L - 2) i = u i
  u4 : ∀ i, i < L → nextColumns u (L - 1) i = v4 i
  v43 : ∀ i, i < L → nextColumns v4 L i = v3 i
  v32 : ∀ i, i < L → nextColumns v3 L i = v2 i
  v21 : ∀ i, i < L → nextColumns v2 L i = v1 i
  v1p : ∀ i, i < L → nextColumns v1 L i = p i

def physicalFrame (L i : Nat) (v1 v2 v3 v4 u w : Nat → Nat) : Frame :=
  ⟨w (i-1),carry w i,carry w (L-2-i+1),
    u (i-1),carry u i,carry u (L-1-i+1),
    carry v4 i,carry v4 (L-i),carry v3 i,carry v3 (L-i),
    carry v2 i,carry v2 (L-i),carry v1 i,carry v1 (L-i)⟩

private theorem reverse_choice (q : Nat → Nat) (N i : Nat)
    (ha : Admissible N q) (hi : i < N) :
    carry q (N-i) = q i / 10 ∨ carry q (N-i) = (q i + 1) / 10 := by
  have h := (folded_carry_transition q N i hi ha.2.2.2.1).2
  have hb := carry_bounded q N ha.2.2.1 (N-1-i) (by omega)
  have hcases : carry q (N-1-i) = 0 ∨ carry q (N-1-i) = 1 := by omega
  rcases hcases with hz | ho
  · rw [hz,Nat.add_zero] at h
    exact Or.inl h
  · rw [ho] at h
    exact Or.inr h

private theorem overflow_adjacent_digits (q : Nat → Nat) (N i : Nat)
    (ha : Admissible N q) (hc : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i =
      (q i + carry q i) % 10 + (q (i-1) + carry q (N-i)) % 10 := by
  have hd := folded_delay_update q N (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,
    show N-1-(i-1)=N-i by omega] at hd
  rw [folded_emission_overflow q N i hi hc,hd]

private theorem preceding_reverse (q : Nat → Nat) (N i : Nat)
    (ha : Admissible N q) (hi0 : 0 < i) (hi : i < N) :
    carry q (N-i+1) = (q (i-1) + carry q (N-i)) / 10 := by
  have h := (folded_carry_transition q N (i-1) (by omega) ha.2.2.2.1).2
  simpa only [show N-(i-1)=N-i+1 by omega,
    show N-1-(i-1)=N-i by omega] using h

private theorem zero_initial_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hc : carry q L = 0)
    (hsmall : q 0 ≤ 8) (hout : nextColumns q L 0 = 2 * q 0) :
    carry q 1 = 0 ∧ carry q (L-1) = 0 := by
  have hlow : carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    omega
  have hz : carry q 0 = 0 := rfl
  have he := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hc
  simp only [Nat.zero_add,Nat.add_zero,Nat.sub_zero,hout,hlow,hc,hz] at he
  exact ⟨hlow,by omega⟩

private theorem physical_initial (L : Nat) (p v1 v2 v3 v4 u w : Nat → Nat)
    (h : SixRows L p v1 v2 v3 v4 u w) :
    physicalFrame L 1 v1 v2 v3 v4 u w = initial := by
  have hL := h.width
  have hwlow : carry w 1 = 0 := by
    change (w 0 + 0) / 10 = 0
    rw [h.hw]
  have hulow : carry u 1 = 1 := by
    change (u 0 + 0) / 10 = 1
    rw [h.hu]
  have hp4 := zero_initial_ports v4 L h.a4 h.c4 (by have hh := h.h4; omega)
    (by rw [h.v43 0 (by omega),h.h3,h.h4])
  have hp3 := zero_initial_ports v3 L h.a3 h.c3 (by have hh := h.h3; omega)
    (by rw [h.v32 0 (by omega),h.h2,h.h3])
  have hp2 := zero_initial_ports v2 L h.a2 h.c2 (by have hh := h.h2; omega)
    (by rw [h.v21 0 (by omega),h.h1,h.h2])
  have hp1 := zero_initial_ports v1 L h.a1 h.c1 (by have hh := h.h1; omega)
    (by rw [h.v1p 0 (by omega),h.hp,h.h1])
  simp only [physicalFrame,initial,Nat.reduceSub,
    show L-2-1+1=L-2 by omega,show L-1-1+1=L-1 by omega,
    h.hw,h.hu,hwlow,hulow,h.cw,h.cu,
    hp4.1,hp4.2,hp3.1,hp3.2,hp2.1,hp2.2,hp1.1,hp1.2]

/-- One certificate step is supplied by the same physical rows, without
choosing any new digit realization or independent carry assignment. -/
private theorem physical_step (wanted L i : Nat) (p v1 v2 v3 v4 u w : Nat → Nat)
    (h : SixRows L p v1 v2 v3 v4 u w)
    (hi0 : 0 < i) (hi : i < L-2) (hemitted : p i = wanted) :
    Next wanted (physicalFrame L i v1 v2 v3 v4 u w)
      (physicalFrame L (i+1) v1 v2 v3 v4 u w) := by
  have hwbound := h.aw.2.2.1 i hi
  have bwbound := carry_bounded w (L-2) h.aw.2.2.1 (L-2-i) (by omega)
  have bubound := carry_bounded u (L-1) h.au.2.2.1 (L-1-i) (by omega)
  have z4bound := carry_bounded v4 L h.a4.2.2.1 (L-1-i) (by omega)
  have z3bound := carry_bounded v3 L h.a3.2.2.1 (L-1-i) (by omega)
  have z2bound := carry_bounded v2 L h.a2.2.2.1 (L-1-i) (by omega)
  have z1bound := carry_bounded v1 L h.a1.2.2.1 (L-1-i) (by omega)
  refine ⟨⟨w i,by omega⟩,⟨carry w (L-2-i),by omega⟩,
    ⟨carry u (L-1-i),by omega⟩,⟨carry v4 (L-1-i),by omega⟩,
    ⟨carry v3 (L-1-i),by omega⟩,⟨carry v2 (L-1-i),by omega⟩,
    ⟨carry v1 (L-1-i),by omega⟩,?_⟩
  change step wanted (physicalFrame L i v1 v2 v3 v4 u w)
      (w i) (carry w (L-2-i)) (carry u (L-1-i))
      (carry v4 (L-1-i)) (carry v3 (L-1-i))
      (carry v2 (L-1-i)) (carry v1 (L-1-i)) =
    some (physicalFrame L (i+1) v1 v2 v3 v4 u w)
  have hwemit := overflow_adjacent_digits w (L-2) i h.aw h.cw hi0 hi
  rw [h.wu i (by omega)] at hwemit
  have huemit := overflow_adjacent_digits u (L-1) i h.au h.cu hi0 (by omega)
  rw [h.u4 i (by omega)] at huemit
  have h4emit := folded_emission_no_overflow v4 L i (by omega) h.a4.2.2.2.1 h.c4
  rw [h.v43 i (by omega)] at h4emit
  have h3emit := folded_emission_no_overflow v3 L i (by omega) h.a3.2.2.2.1 h.c3
  rw [h.v32 i (by omega)] at h3emit
  have h2emit := folded_emission_no_overflow v2 L i (by omega) h.a2.2.2.2.1 h.c2
  rw [h.v21 i (by omega)] at h2emit
  have h1emit := folded_emission_no_overflow v1 L i (by omega) h.a1.2.2.2.1 h.c1
  rw [h.v1p i (by omega)] at h1emit
  have hwback := preceding_reverse w (L-2) i h.aw hi0 hi
  have huback := preceding_reverse u (L-1) i h.au hi0 (by omega)
  have hwchoice := reverse_choice w (L-2) i h.aw hi
  have huchoice := reverse_choice u (L-1) i h.au (by omega)
  have h4back := (folded_carry_transition v4 L i (by omega) h.a4.2.2.2.1).2
  have h3back := (folded_carry_transition v3 L i (by omega) h.a3.2.2.2.1).2
  have h2back := (folded_carry_transition v2 L i (by omega) h.a2.2.2.2.1).2
  have h1back := (folded_carry_transition v1 L i (by omega) h.a1.2.2.2.1).2
  have hguard :
      carry w (L-2-i+1) = (w (i-1) + carry w (L-2-i)) / 10 ∧
      (carry w (L-2-i) = w i / 10 ∨
        carry w (L-2-i) = (w i+1) / 10) ∧
      carry u (L-1-i+1) = (u (i-1) + carry u (L-1-i)) / 10 ∧
      (carry u (L-1-i) = u i / 10 ∨
        carry u (L-1-i) = (u i+1) / 10) ∧
      u i ≤ 18 ∧ v4 i ≤ 18 ∧
      carry v4 (L-i) = (v4 i + carry v4 (L-1-i)) / 10 ∧
      carry v3 (L-i) = (v3 i + carry v3 (L-1-i)) / 10 ∧
      carry v2 (L-i) = (v2 i + carry v2 (L-1-i)) / 10 ∧
      carry v1 (L-i) = (v1 i + carry v1 (L-1-i)) / 10 ∧ p i = wanted :=
    ⟨hwback,hwchoice,huback,huchoice,h.au.2.2.1 i (by omega),
      h.a4.2.2.1 i (by omega),h4back,h3back,h2back,h1back,hemitted⟩
  dsimp only [step,physicalFrame]
  rw [←hwemit,←huemit,←h4emit,←h3emit,←h2emit,←h1emit]
  rw [if_pos hguard]
  have hnext (q : Nat → Nat) :
      carry q (i+1) = (q i + carry q i) / 10 := rfl
  simp only [show i+1-1=i by omega,
    show L-2-(i+1)+1=L-2-i by omega,
    show L-1-(i+1)+1=L-1-i by omega,
    show L-(i+1)=L-1-i by omega,hnext]

/-- A six-row history with the forced heads cannot emit nine initial
coefficient nines and then either9 or16. All six full row identities
and their actual carried alignment are retained. -/
theorem six_earlier_no_tenth_nine_or_return (t L : Nat) (d : Nat → Nat)
    (hL : 13 ≤ L) (hhead : columnSum d L 0 = 16)
    (hclock : SixEarlier t L d)
    (hnines : ∀ i, 1 ≤ i → i ≤ 9 → columnSum d L i = 9)
    (htail : columnSum d L 10 = 9 ∨ columnSum d L 10 = 16) :
    False := by
  obtain ⟨e1,e2,e3,e4,e5,e6,he1,he2,he3,he4,he5,he6,
    hc1,hc2,hc3,hc4,hc5,hc6,hp1,hp2,hp3,hp4,hp5,hp6,
    hs1,hs2,hs3,hs4,hs5,hs6⟩ := hclock
  let p := columnSum d L
  let v1 := columnSum e1 L
  let v2 := columnSum e2 L
  let v3 := columnSum e3 L
  let v4 := columnSum e4 L
  let u := columnSum e5 (L-1)
  let w := columnSum e6 (L-2)
  have hrows : SixRows L p v1 v2 v3 v4 u w := {
    width := hL
    aw := canonical_admissible _ _ _ he6
    au := canonical_admissible _ _ _ he5
    a4 := canonical_admissible _ _ _ he4
    a3 := canonical_admissible _ _ _ he3
    a2 := canonical_admissible _ _ _ he2
    a1 := canonical_admissible _ _ _ he1
    cw := hc6
    cu := hc5
    c4 := hc4
    c3 := hc3
    c2 := hc2
    c1 := hc1
    hw := hp6.1
    hu := hp5.1
    h4 := hp4.1
    h3 := hp3.1
    h2 := hp2.1
    h1 := hp1.1
    hp := hhead
    wu := hs6
    u4 := hs5
    v43 := hs4
    v32 := hs3
    v21 := hs2
    v1p := hs1
  }
  apply no_tenth_step (fun n => physicalFrame L (n+1) v1 v2 v3 v4 u w)
  · exact physical_initial L p v1 v2 v3 v4 u w hrows
  · intro n hn
    exact physical_step 9 L (n+1) p v1 v2 v3 v4 u w hrows
      (by omega) (by omega) (hnines (n+1) (by omega) (by omega))
  · rcases htail with h9 | h16
    · exact Or.inl (physical_step 9 L 10 p v1 v2 v3 v4 u w hrows
        (by decide) (by omega) h9)
    · exact Or.inr (physical_step 16 L 10 p v1 v2 v3 v4 u w hrows
        (by decide) (by omega) h16)

/-- A late actual nonfull A0 target can only have one of the six small
positive gaps. The real canonical history is retained through
EarlierClock; no scalar completion substitutes for that history. -/
theorem actual_A0_gap_le_six (t L m : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hm : 1 ≤ m) (hwide : 2*m+9 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m+5) = ZeroGapA.target m 0) :
    m ≤ 6 := by
  apply Classical.byContradiction
  intro hlarge
  have hm7 : 7 ≤ m := by omega
  obtain ⟨e,f,g,h,_he,_hf,_hg,_hh,_hce,_hcf,_hcg,_hch,
    _hsource,_hrow,hh0,hrun,hreturn,_hse,_hsf,_hsg,_hsh,hclock⟩ :=
    actual_A0_earlier_clock t L m d ht hm hwide hcan hp
  apply six_earlier_no_tenth_nine_or_return (t-4) (L-2) h
    (by omega) hh0 hclock
    (fun i hi hi9 => (hrun i hi (by omega)).1)
  by_cases heq : m = 7
  · right
    simpa only [heq,Nat.reduceAdd] using hreturn
  · left
    exact (hrun 10 (by decide) (by omega)).1

#print axioms six_earlier_no_tenth_nine_or_return
#print axioms actual_A0_gap_le_six

end Actual196AZeroSixClockGapBound
