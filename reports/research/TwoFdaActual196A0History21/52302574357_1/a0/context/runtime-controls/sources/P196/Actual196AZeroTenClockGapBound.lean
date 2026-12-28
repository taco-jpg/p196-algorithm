import P196.Actual196AZeroTaggedClock

/-!
The tag0 history has a ninth predecessor with leading coefficient1.
Its actual tenth predecessor must overflow with leading coefficient10.
This module adds that same predecessor to the exact tagged-row machine.
The closed finite certificates exclude six coefficient nines followed by9
or16, giving tag0 m<=3 and the actual late A0 bound m<=4.
All dependencies and this source remain strict-pending.
-/

namespace Actual196AZeroTenClockGapBound

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open Actual196AZeroEarlierInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

structure Frame where
  rPrev : Nat
  rLow : Nat
  rHigh : Nat
  inner : Actual196AZeroTaggedClock.Frame
  deriving DecidableEq

def Guard (s : Frame) (a br : Nat) : Prop :=
  s.rHigh = (s.rPrev + br) / 10 ∧
    (br = a / 10 ∨ br = (a + 1) / 10) ∧
    (a + s.rLow) % 10 + (s.rPrev + br) % 10 ≤ 18

local instance guardDecidable (s : Frame) (a br : Nat) :
    Decidable (Guard s a br) := by
  unfold Guard
  infer_instance

def step (i wanted : Nat) (s : Frame)
    (a br bx byy bz bw bu z4 z3 z2 z1 : Nat) : Option Frame :=
  let x := (a + s.rLow) % 10 + (s.rPrev + br) % 10
  if Guard s a br then
    match Actual196AZeroTaggedClock.step 0 i wanted s.inner
        x bx byy bz bw bu z4 z3 z2 z1 with
    | none => none
    | some q => some ⟨a,(a+s.rLow)/10,br,q⟩
  else none

def Next (i wanted : Nat) (s t : Frame) : Prop :=
  ∃ a : Fin 19, ∃ br bx byy bz bw bu z4 z3 z2 z1 : Fin 2,
    step i wanted s a.val br.val bx.val byy.val bz.val
      bw.val bu.val z4.val z3.val z2.val z1.val = some t

/-- The upper four bit choices are checked before the six inner choices.
This is the same complete finite domain as Next, with early rejection. -/
def Certificate (i wanted : Nat) (s : Frame) (next : List Frame) : Prop :=
  ∀ a : Fin 19, ∀ br bx byy bz : Fin 2,
    if Guard s a.val br.val then
      match Actual196AZeroTaggedClock.upperStep 0 i s.inner.upper
        ((a.val+s.rLow)%10+(s.rPrev+br.val)%10) bx.val byy.val bz.val with
      | none => True
      | some (w,t) =>
        ∀ bw bu z4 z3 z2 z1 : Fin 2,
          match Actual196AZeroSixClockGapBound.step wanted s.inner.base w
            bw.val bu.val z4.val z3.val z2.val z1.val with
          | none => True
          | some q => (⟨a.val,(a.val+s.rLow)/10,br.val,⟨t,q⟩⟩ : Frame) ∈ next
    else True

local instance certificateDecidable (i wanted : Nat) (s : Frame)
    (next : List Frame) : Decidable (Certificate i wanted s next) := by
  unfold Certificate
  refine @Nat.decidableForallFin 19 _ (fun a => ?_)
  refine @Nat.decidableForallFin 2 _ (fun br => ?_)
  refine @Nat.decidableForallFin 2 _ (fun bx => ?_)
  refine @Nat.decidableForallFin 2 _ (fun byy => ?_)
  refine @Nat.decidableForallFin 2 _ (fun bz => ?_)
  split
  · cases Actual196AZeroTaggedClock.upperStep 0 i s.inner.upper
        ((a.val+s.rLow)%10+(s.rPrev+br.val)%10) bx.val byy.val bz.val with
    | none => infer_instance
    | some pair =>
        rcases pair with ⟨w,t⟩
        refine @Nat.decidableForallFin 2 _ (fun bw => ?_)
        refine @Nat.decidableForallFin 2 _ (fun bu => ?_)
        refine @Nat.decidableForallFin 2 _ (fun z4 => ?_)
        refine @Nat.decidableForallFin 2 _ (fun z3 => ?_)
        refine @Nat.decidableForallFin 2 _ (fun z2 => ?_)
        refine @Nat.decidableForallFin 2 _ (fun z1 => ?_)
        cases Actual196AZeroSixClockGapBound.step wanted s.inner.base w
          bw.val bu.val z4.val z3.val z2.val z1.val <;> infer_instance
  · infer_instance

attribute [local irreducible] Certificate

def initial : Frame := ⟨10,1,1,Actual196AZeroTaggedClock.initial 0⟩

def level : Nat → List Frame
  | 0 => [⟨10,1,1,⟨⟨0,0,0,0,0,0,0,1⟩,⟨9,0,1,10,1,1,0,0,0,0,0,0,0,0⟩⟩⟩]
  | 1 => [⟨1,0,0,⟨⟨0,0,0,0,0,1,0,1⟩,⟨9,0,1,9,1,0,0,1,0,0,0,0,0,1⟩⟩⟩,
    ⟨10,1,1,⟨⟨0,0,0,0,0,1,0,1⟩,⟨9,0,1,9,1,0,0,1,0,0,0,0,0,1⟩⟩⟩]
  | 2 => [⟨7,0,0,⟨⟨0,0,1,0,1,1,1,1⟩,⟨11,1,1,1,0,0,1,0,0,0,0,1,0,1⟩⟩⟩,
    ⟨7,0,0,⟨⟨0,0,1,0,1,1,1,1⟩,⟨11,1,1,1,0,0,1,1,0,1,0,0,1,1⟩⟩⟩,
    ⟨16,1,1,⟨⟨0,0,1,0,1,1,1,1⟩,⟨11,1,1,1,0,0,1,0,0,0,0,1,0,1⟩⟩⟩,
    ⟨16,1,1,⟨⟨0,0,1,0,1,1,1,1⟩,⟨11,1,1,1,0,0,1,1,0,1,0,0,1,1⟩⟩⟩]
  | 3 => [⟨9,0,1,⟨⟨0,1,0,0,1,0,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,0,1⟩⟩⟩,
    ⟨9,0,1,⟨⟨0,1,0,0,1,0,1,1⟩,⟨0,0,0,2,0,0,0,1,0,1,1,0,1,1⟩⟩⟩]
  | 4 => [⟨11,1,1,⟨⟨0,0,1,0,0,1,1,0⟩,⟨1,0,0,1,0,0,0,1,0,0,1,0,0,1⟩⟩⟩,
    ⟨11,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨2,0,0,2,0,0,0,0,0,0,1,1,1,1⟩⟩⟩,
    ⟨12,1,1,⟨⟨0,0,1,0,0,1,1,0⟩,⟨9,0,1,10,1,1,0,1,0,0,1,0,0,1⟩⟩⟩,
    ⟨12,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,0,1⟩⟩⟩,
    ⟨13,1,1,⟨⟨0,0,0,0,0,0,1,0⟩,⟨11,1,1,2,0,0,0,0,0,0,1,1,1,1⟩⟩⟩]
  | 5 => [⟨7,0,0,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩⟩,
    ⟨16,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩⟩]
  | 6 => [⟨2,0,0,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩,
    ⟨7,0,0,⟨⟨0,1,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩,
    ⟨9,0,1,⟨⟨0,1,0,0,1,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩,
    ⟨9,0,1,⟨⟨0,1,1,0,1,0,1,0⟩,⟨1,0,0,1,0,0,0,1,0,0,1,0,1,0⟩⟩⟩,
    ⟨11,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩,
    ⟨16,1,1,⟨⟨0,1,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩]
  | _ => []

private theorem row_0_0 :
    Certificate 1 9 (⟨10,1,1,⟨⟨0,0,0,0,0,0,0,1⟩,⟨9,0,1,10,1,1,0,0,0,0,0,0,0,0⟩⟩⟩) (level 1) := by
  decide +kernel

private theorem row_1_0 :
    Certificate 2 9 (⟨1,0,0,⟨⟨0,0,0,0,0,1,0,1⟩,⟨9,0,1,9,1,0,0,1,0,0,0,0,0,1⟩⟩⟩) (level 2) := by
  decide +kernel

private theorem row_1_1 :
    Certificate 2 9 (⟨10,1,1,⟨⟨0,0,0,0,0,1,0,1⟩,⟨9,0,1,9,1,0,0,1,0,0,0,0,0,1⟩⟩⟩) (level 2) := by
  decide +kernel

private theorem row_2_0 :
    Certificate 3 9 (⟨7,0,0,⟨⟨0,0,1,0,1,1,1,1⟩,⟨11,1,1,1,0,0,1,0,0,0,0,1,0,1⟩⟩⟩) (level 3) := by
  decide +kernel

private theorem row_2_1 :
    Certificate 3 9 (⟨7,0,0,⟨⟨0,0,1,0,1,1,1,1⟩,⟨11,1,1,1,0,0,1,1,0,1,0,0,1,1⟩⟩⟩) (level 3) := by
  decide +kernel

private theorem row_2_2 :
    Certificate 3 9 (⟨16,1,1,⟨⟨0,0,1,0,1,1,1,1⟩,⟨11,1,1,1,0,0,1,0,0,0,0,1,0,1⟩⟩⟩) (level 3) := by
  decide +kernel

private theorem row_2_3 :
    Certificate 3 9 (⟨16,1,1,⟨⟨0,0,1,0,1,1,1,1⟩,⟨11,1,1,1,0,0,1,1,0,1,0,0,1,1⟩⟩⟩) (level 3) := by
  decide +kernel

private theorem row_3_0 :
    Certificate 4 9 (⟨9,0,1,⟨⟨0,1,0,0,1,0,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,0,1⟩⟩⟩) (level 4) := by
  decide +kernel

private theorem row_3_1 :
    Certificate 4 9 (⟨9,0,1,⟨⟨0,1,0,0,1,0,1,1⟩,⟨0,0,0,2,0,0,0,1,0,1,1,0,1,1⟩⟩⟩) (level 4) := by
  decide +kernel

private theorem row_4_0 :
    Certificate 5 9 (⟨11,1,1,⟨⟨0,0,1,0,0,1,1,0⟩,⟨1,0,0,1,0,0,0,1,0,0,1,0,0,1⟩⟩⟩) (level 5) := by
  decide +kernel

private theorem row_4_1 :
    Certificate 5 9 (⟨11,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨2,0,0,2,0,0,0,0,0,0,1,1,1,1⟩⟩⟩) (level 5) := by
  decide +kernel

private theorem row_4_2 :
    Certificate 5 9 (⟨12,1,1,⟨⟨0,0,1,0,0,1,1,0⟩,⟨9,0,1,10,1,1,0,1,0,0,1,0,0,1⟩⟩⟩) (level 5) := by
  decide +kernel

private theorem row_4_3 :
    Certificate 5 9 (⟨12,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,0,1⟩⟩⟩) (level 5) := by
  decide +kernel

private theorem row_4_4 :
    Certificate 5 9 (⟨13,1,1,⟨⟨0,0,0,0,0,0,1,0⟩,⟨11,1,1,2,0,0,0,0,0,0,1,1,1,1⟩⟩⟩) (level 5) := by
  decide +kernel

private theorem row_5_0 :
    Certificate 6 9 (⟨7,0,0,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩⟩) (level 6) := by
  decide +kernel

private theorem row_5_1 :
    Certificate 6 9 (⟨16,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩⟩) (level 6) := by
  decide +kernel

private theorem row_6_0 :
    Certificate 7 9 (⟨2,0,0,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) (level 7) := by
  decide +kernel

private theorem row_6_1 :
    Certificate 7 9 (⟨7,0,0,⟨⟨0,1,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) (level 7) := by
  decide +kernel

private theorem row_6_2 :
    Certificate 7 9 (⟨9,0,1,⟨⟨0,1,0,0,1,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) (level 7) := by
  decide +kernel

private theorem row_6_3 :
    Certificate 7 9 (⟨9,0,1,⟨⟨0,1,1,0,1,0,1,0⟩,⟨1,0,0,1,0,0,0,1,0,0,1,0,1,0⟩⟩⟩) (level 7) := by
  decide +kernel

private theorem row_6_4 :
    Certificate 7 9 (⟨11,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) (level 7) := by
  decide +kernel

private theorem row_6_5 :
    Certificate 7 9 (⟨16,1,1,⟨⟨0,1,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) (level 7) := by
  decide +kernel

private theorem level_step (n : Nat) (hn : n < 7) (s : Frame)
    (hs : s ∈ level n) : Certificate (n+1) 9 s (level (n+1)) := by
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    exact row_0_0
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact row_1_0
    · exact row_1_1
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact row_2_0
    · exact row_2_1
    · exact row_2_2
    · exact row_2_3
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact row_3_0
    · exact row_3_1
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact row_4_0
    · exact row_4_1
    · exact row_4_2
    · exact row_4_3
    · exact row_4_4
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl
    · exact row_5_0
    · exact row_5_1
  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact row_6_0
    · exact row_6_1
    · exact row_6_2
    · exact row_6_3
    · exact row_6_4
    · exact row_6_5

private theorem return_row_0 :
    Certificate 7 16 (⟨2,0,0,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) [] := by
  decide +kernel

private theorem return_row_1 :
    Certificate 7 16 (⟨7,0,0,⟨⟨0,1,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) [] := by
  decide +kernel

private theorem return_row_2 :
    Certificate 7 16 (⟨9,0,1,⟨⟨0,1,0,0,1,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) [] := by
  decide +kernel

private theorem return_row_3 :
    Certificate 7 16 (⟨9,0,1,⟨⟨0,1,1,0,1,0,1,0⟩,⟨1,0,0,1,0,0,0,1,0,0,1,0,1,0⟩⟩⟩) [] := by
  decide +kernel

private theorem return_row_4 :
    Certificate 7 16 (⟨11,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) [] := by
  decide +kernel

private theorem return_row_5 :
    Certificate 7 16 (⟨16,1,1,⟨⟨0,1,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) [] := by
  decide +kernel

private theorem no_return_certificate (s : Frame) (hs : s ∈ level 6) :
    Certificate 7 16 s [] := by
  simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact return_row_0
  · exact return_row_1
  · exact return_row_2
  · exact return_row_3
  · exact return_row_4
  · exact return_row_5

attribute [local semireducible] Certificate

private theorem certificate_mem (i wanted : Nat) (s t : Frame)
    (next : List Frame) (hc : Certificate i wanted s next)
    (hn : Next i wanted s t) : t ∈ next := by
  obtain ⟨a,br,bx,byy,bz,bw,bu,z4,z3,z2,z1,hstep⟩ := hn
  have htop := hc a br bx byy bz
  by_cases hg : Guard s a.val br.val
  · simp only [if_pos hg] at htop
    cases hu : Actual196AZeroTaggedClock.upperStep 0 i s.inner.upper
        ((a.val+s.rLow)%10+(s.rPrev+br.val)%10)
        bx.val byy.val bz.val with
    | none =>
        have hbad : (none : Option Frame) = some t := by
          simpa only [step,if_pos hg,Actual196AZeroTaggedClock.step,hu]
            using hstep
        cases hbad
    | some pair =>
        obtain ⟨w,upper⟩ := pair
        simp only [hu] at htop
        have hlow := htop bw bu z4 z3 z2 z1
        cases hb : Actual196AZeroSixClockGapBound.step wanted s.inner.base w
            bw.val bu.val z4.val z3.val z2.val z1.val with
        | none =>
            have hbad : (none : Option Frame) = some t := by
              simpa only [step,if_pos hg,Actual196AZeroTaggedClock.step,hu,hb]
                using hstep
            cases hbad
        | some base =>
            have ht :
                (⟨a.val,(a.val+s.rLow)/10,br.val,⟨upper,base⟩⟩ : Frame) = t :=
              Option.some.inj (by
                simpa only [step,if_pos hg,Actual196AZeroTaggedClock.step,hu,hb]
                  using hstep)
            have hm :
                (⟨a.val,(a.val+s.rLow)/10,br.val,⟨upper,base⟩⟩ : Frame) ∈ next := by
              simpa only [hb] using hlow
            exact ht ▸ hm
  · have hbad : (none : Option Frame) = some t := by
      simpa only [step,if_neg hg] using hstep
    cases hbad

private theorem next_mem (n : Nat) (hn : n < 7) (s t : Frame)
    (hs : s ∈ level n) (hst : Next (n+1) 9 s t) :
    t ∈ level (n+1) :=
  certificate_mem (n+1) 9 s t (level (n+1)) (level_step n hn s hs) hst

private theorem no_seventh_step (f : Nat → Frame)
    (h0 : f 0 = initial)
    (hnext : ∀ n, n < 6 → Next (n+1) 9 (f n) (f (n+1)))
    (htail : Next 7 9 (f 6) (f 7) ∨ Next 7 16 (f 6) (f 7)) :
    False := by
  have hmem : ∀ n, n ≤ 6 → f n ∈ level n := by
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
  · have hbad := next_mem 6 (by decide) (f 6) (f 7)
      (hmem 6 (by decide)) h9
    simp only [level,List.not_mem_nil] at hbad
  · have hbad := certificate_mem 7 16 (f 6) (f 7) []
      (no_return_certificate (f 6) (hmem 6 (by decide))) h16
    exact List.not_mem_nil hbad

/-- The same nine actual rows plus their genuine overflowing predecessor. -/
structure TenRows (L : Nat) (p v1 v2 v3 v4 u w z y x r : Nat → Nat) : Prop where
  nine : Actual196AZeroTaggedClock.NineRows 0 L p v1 v2 v3 v4 u w z y x
  ar : Admissible (L-3) r
  cr : carry r (L-3) = 1
  head : r 0 = 10
  rx : ∀ i, i < L-2 → nextColumns r (L-3) i = x i

def physicalFrame (L i : Nat) (v1 v2 v3 v4 u w z y x r : Nat → Nat) : Frame :=
  ⟨r (i-1),carry r i,carry r (L-3-i+1),
    Actual196AZeroTaggedClock.physicalFrame 0 L i v1 v2 v3 v4 u w z y x⟩

/- The next three scalar helpers are exact attributed reuse from
Actual196AZeroSixClockGapBound; only the added row is new here. -/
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


private theorem carry_lt_two (q : Nat → Nat) (N k : Nat)
    (ha : Admissible N q) (hk : k ≤ N) : carry q k < 2 := by
  have h := carry_bounded q N ha.2.2.1 k hk
  omega

private theorem physical_initial (L : Nat)
    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)
    (h : TenRows L p v1 v2 v3 v4 u w z y x r) :
    physicalFrame L 1 v1 v2 v3 v4 u w z y x r = initial := by
  have hwidth := h.nine.base.width
  have hi : L-3-1+1 = L-3 := by omega
  have hlow : carry r 1 = 1 := by
    change (r 0 + 0) / 10 = 1
    rw [h.head]
  have hb := Actual196AZeroTaggedClock.physical_initial 0 L
    p v1 v2 v3 v4 u w z y x h.nine
  simp only [physicalFrame,initial,Nat.reduceSub,hi,h.head,hlow,h.cr,hb]

private theorem physical_step_eq (wanted L i : Nat)
    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)
    (h : TenRows L p v1 v2 v3 v4 u w z y x r)
    (hi0 : 0 < i) (hi : i < L-3) (hemitted : p i = wanted) :
    step i wanted (physicalFrame L i v1 v2 v3 v4 u w z y x r)
      (r i) (carry r (L-3-i))
      (carry x (L-3-i)) (carry y (L-3-i)) (carry z (L-3-i))
      (carry w (L-2-i)) (carry u (L-1-i))
      (carry v4 (L-1-i)) (carry v3 (L-1-i))
      (carry v2 (L-1-i)) (carry v1 (L-1-i)) =
      some (physicalFrame L (i+1) v1 v2 v3 v4 u w z y x r) := by
  have h8 : eighthGrowth 0 = 0 := rfl
  have h9 : ninthGrowth 0 = 0 := rfl
  have ax : Admissible (L-2) x := by
    simpa only [h8,h9,Nat.sub_zero] using h.nine.upper.ax
  have hemit : x i =
      (r i + carry r i) % 10 + (r (i-1) + carry r (L-3-i)) % 10 :=
    (h.rx i (by omega)).symm.trans
      (overflow_adjacent_digits r (L-3) i h.ar h.cr hi0 hi)
  have hback := preceding_reverse r (L-3) i h.ar hi0 hi
  have hchoice := reverse_choice r (L-3) i h.ar hi
  have hguard : Guard (physicalFrame L i v1 v2 v3 v4 u w z y x r)
      (r i) (carry r (L-3-i)) := by
    dsimp only [Guard,physicalFrame]
    refine ⟨hback,hchoice,?_⟩
    rw [←hemit]
    exact ax.2.2.1 i (by omega)
  have hb := Actual196AZeroTaggedClock.physical_step_eq 0 wanted L i
    p v1 v2 v3 v4 u w z y x h.nine hi0 (by omega) hemitted
  have hbase :
      Actual196AZeroTaggedClock.step 0 i wanted
        (Actual196AZeroTaggedClock.physicalFrame 0 L i v1 v2 v3 v4 u w z y x)
        (x i) (carry x (L-3-i)) (carry y (L-3-i)) (carry z (L-3-i))
        (carry w (L-2-i)) (carry u (L-1-i))
        (carry v4 (L-1-i)) (carry v3 (L-1-i))
        (carry v2 (L-1-i)) (carry v1 (L-1-i)) =
        some (Actual196AZeroTaggedClock.physicalFrame 0 L (i+1)
          v1 v2 v3 v4 u w z y x) := by
    simpa only [h8,h9,Nat.sub_zero,Nat.add_zero,
      show L-2-1-i=L-3-i by omega] using hb
  dsimp only [step,physicalFrame] at hguard ⊢
  rw [if_pos hguard,←hemit,hbase]
  have hnext (q : Nat → Nat) :
      carry q (i+1) = (q i + carry q i) / 10 := rfl
  simp only [show i+1-1=i by omega,
    show L-3-(i+1)+1=L-3-i by omega,hnext]

private theorem physical_next (wanted L i : Nat)
    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)
    (h : TenRows L p v1 v2 v3 v4 u w z y x r)
    (hi0 : 0 < i) (hi : i < L-3) (hemitted : p i = wanted) :
    Next i wanted (physicalFrame L i v1 v2 v3 v4 u w z y x r)
      (physicalFrame L (i+1) v1 v2 v3 v4 u w z y x r) := by
  have h8 : eighthGrowth 0 = 0 := rfl
  have h9 : ninthGrowth 0 = 0 := rfl
  have ax : Admissible (L-2) x := by
    simpa only [h8,h9,Nat.sub_zero] using h.nine.upper.ax
  have ay : Admissible (L-2) y := by
    simpa only [h8,Nat.sub_zero] using h.nine.upper.ay
  refine ⟨⟨r i,by have := h.ar.2.2.1 i hi; omega⟩,
    ⟨carry r (L-3-i),carry_lt_two r (L-3) _ h.ar (by omega)⟩,
    ⟨carry x (L-3-i),carry_lt_two x (L-2) _ ax (by omega)⟩,
    ⟨carry y (L-3-i),carry_lt_two y (L-2) _ ay (by omega)⟩,
    ⟨carry z (L-3-i),carry_lt_two z (L-2) _ h.nine.upper.az (by omega)⟩,
    ⟨carry w (L-2-i),carry_lt_two w (L-2) _ h.nine.base.aw (by omega)⟩,
    ⟨carry u (L-1-i),carry_lt_two u (L-1) _ h.nine.base.au (by omega)⟩,
    ⟨carry v4 (L-1-i),carry_lt_two v4 L _ h.nine.base.a4 (by omega)⟩,
    ⟨carry v3 (L-1-i),carry_lt_two v3 L _ h.nine.base.a3 (by omega)⟩,
    ⟨carry v2 (L-1-i),carry_lt_two v2 L _ h.nine.base.a2 (by omega)⟩,
    ⟨carry v1 (L-1-i),carry_lt_two v1 L _ h.nine.base.a1 (by omega)⟩,?_⟩
  exact physical_step_eq wanted L i p v1 v2 v3 v4 u w z y x r h hi0 hi hemitted

/-- The extra overflowing row excludes six initial nines followed by9 or16.
All ten rows and their ordinary links are the same throughout. -/
theorem tag_zero_no_seventh_nine_or_return (L : Nat)
    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)
    (h : TenRows L p v1 v2 v3 v4 u w z y x r) (hL : 11 ≤ L)
    (hnines : ∀ i, 1 ≤ i → i ≤ 6 → p i = 9)
    (htail : p 7 = 9 ∨ p 7 = 16) : False := by
  apply no_seventh_step
    (fun n => physicalFrame L (n+1) v1 v2 v3 v4 u w z y x r)
  · exact physical_initial L p v1 v2 v3 v4 u w z y x r h
  · intro n hn
    exact physical_next 9 L (n+1) p v1 v2 v3 v4 u w z y x r h
      (by omega) (by omega) (hnines (n+1) (by omega) (by omega))
  · rcases htail with h9 | h16
    · exact Or.inl (physical_next 9 L 7 p v1 v2 v3 v4 u w z y x r h
        (by decide) (by omega) h9)
    · exact Or.inr (physical_next 16 L 7 p v1 v2 v3 v4 u w z y x r h
        (by decide) (by omega) h16)

private theorem outer_one_forces_overflow_ten (q : Nat → Nat) (N : Nat)
    (ha : Admissible N q) (hp : nextColumns q N 0 = 1) :
    carry q N = 1 ∧ q 0 = 10 := by
  have hpos := ha.2.1
  have hq0 := ha.2.2.1 0 ha.1
  have hb := carry_bounded q N ha.2.2.1 N (Nat.le_refl N)
  have hlb := carry_bounded q N ha.2.2.1 1 (by have := ha.1; omega)
  have hrb := carry_bounded q N ha.2.2.1 (N-1) (by omega)
  have hl : carry q 1 = q 0 / 10 := by
    change (q 0 + 0) / 10 = q 0 / 10
    rw [Nat.add_zero]
  have hr := (folded_carry_transition q N 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hr
  by_cases hg : carry q N = 0
  · have he := next_column_no_overflow q N 0 ha.1 ha.2.2.2.1 hg
    have hc0 : carry q 0 = 0 := rfl
    simp only [Nat.zero_add,Nat.sub_zero,hg,hc0,Nat.add_zero] at he
    exfalso
    omega
  · have hone : carry q N = 1 := by omega
    have he := next_column_overflow_outer q N ha.1 hone
    exact ⟨hone,by omega⟩

/-- The common tag0 witness has a genuine tenth predecessor. Its
overflowing head10 supplies the extra row used in the finite obstruction. -/
theorem joined_tag_zero_gap_le_three (t L m : Nat)
    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat)
    (hjoined : Actual196AZeroTaggedClock.JoinedNine t L 0
      d e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (ht : 10 ≤ t) (hm : 1 ≤ m) (hwide : 2*m+7 ≤ L)
    (hhead : columnSum d L 0 = 16)
    (hnines : ∀ i, 1 ≤ i → i < m+3 → columnSum d L i = 9)
    (htail : columnSum d L (m+3) = 16) : m ≤ 3 := by
  have _hm_positive : 1 ≤ m := hm
  apply Classical.byContradiction
  intro hmnot
  have hm4 : 4 ≤ m := by omega
  have rows := Actual196AZeroTaggedClock.joined_rows t L 0
    d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined (by omega) hhead
  have hthree := hjoined.2
  obtain ⟨_hj,_he7,_he8,he9,_hc7,_hp7,_hsecond,_hc8,_hp8,_hc9,hp9,
    _hs7,_hs8,_hs9⟩ := hthree
  have h8 : eighthGrowth 0 = 0 := rfl
  have h9 : ninthGrowth 0 = 0 := rfl
  simp only [h8,h9,Nat.sub_zero] at he9 hp9
  obtain ⟨e10,K,he10,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns (t-6-3) (L-2) e9 (by omega) he9
  let p := columnSum d L
  let v1 := columnSum e1 L
  let v2 := columnSum e2 L
  let v3 := columnSum e3 L
  let v4 := columnSum e4 L
  let u := columnSum e5 (L-1)
  let w := columnSum e6 (L-2)
  let z := columnSum e7 (L-2)
  let y := columnSum e8 (L-2)
  let x := columnSum e9 (L-2)
  let r := columnSum e10 K
  change nextWidth r K = L-2 at hW
  change (∀ i, i < L-2 → nextColumns r K i = x i) at hcols
  have ha : Admissible K r := canonical_admissible _ _ _ he10
  have hp0 : nextColumns r K 0 = 1 :=
    (hcols 0 (by omega)).trans hp9.1
  obtain ⟨hc,hr0⟩ := outer_one_forces_overflow_ten r K ha hp0
  have hKL : K = L-3 := by
    have hw := hW
    simp only [nextWidth,hc,Nat.one_ne_zero,if_false] at hw
    omega
  subst K
  have hten : TenRows L p v1 v2 v3 v4 u w z y x r :=
    ⟨rows,ha,hc,hr0,hcols⟩
  have hlast : p 7 = 9 ∨ p 7 = 16 := by
    by_cases hm_eq : m = 4
    · right
      simpa only [hm_eq,Nat.reduceAdd] using htail
    · exact Or.inl (hnines 7 (by decide) (by omega))
  exact tag_zero_no_seventh_nine_or_return L p v1 v2 v3 v4 u w z y x r
    hten (by omega) (fun i hi hi6 => hnines i hi (by omega)) hlast

/-- The late actual nonfull A0 family has only the four small positive gaps.
The canonical nine-row tag and its genuine extra tag0 predecessor are
retained; no scalar completion substitutes for an actual orbit row. -/
theorem actual_A0_gap_le_four (t L m : Nat) (d : Nat → Nat)
    (ht : 113 ≤ t) (hm : 1 ≤ m) (hwide : 2*m+9 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m+5) = ZeroGapA.target m 0) :
    m ≤ 4 := by
  obtain ⟨e,f,g,h,_he,_hf,_hg,_hh,_hce,_hcf,_hcg,_hch,
    _hsource,_hrow,hh0,hrun,hreturn,_hse,_hsf,_hsg,_hsh,
    j,e1,e2,e3,e4,e5,e6,e7,e8,e9,hjoined,htags,_hm6⟩ :=
    Actual196AZeroTaggedClock.actual_A0_tagged_earlier
      t L m d ht hm hwide hcan hp
  rcases htags with hz | htwo
  · subst j
    have hm3 := joined_tag_zero_gap_le_three (t-4) (L-2) m
      h e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined (by omega) hm
      (by omega) hh0 (fun i hi him => (hrun i hi him).1) hreturn
    omega
  · exact htwo.2

/- Public proof aliases for exact same-row continuation. Every existing
statement, proof body, finite certificate and printed endpoint is unchanged. -/

theorem ten_certificate_mem (i wanted : Nat) (s t : Frame)
    (next : List Frame) (hc : Certificate i wanted s next)
    (hn : Next i wanted s t) : t ∈ next :=
  certificate_mem i wanted s t next hc hn

theorem ten_next_mem (n : Nat) (hn : n < 7) (s t : Frame)
    (hs : s ∈ level n) (hst : Next (n+1) 9 s t) :
    t ∈ level (n+1) :=
  next_mem n hn s t hs hst

theorem ten_physical_initial (L : Nat)
    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)
    (h : TenRows L p v1 v2 v3 v4 u w z y x r) :
    physicalFrame L 1 v1 v2 v3 v4 u w z y x r = initial :=
  physical_initial L p v1 v2 v3 v4 u w z y x r h

theorem ten_physical_next (wanted L i : Nat)
    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)
    (h : TenRows L p v1 v2 v3 v4 u w z y x r)
    (hi0 : 0 < i) (hi : i < L-3) (hemitted : p i = wanted) :
    Next i wanted (physicalFrame L i v1 v2 v3 v4 u w z y x r)
      (physicalFrame L (i+1) v1 v2 v3 v4 u w z y x r) :=
  physical_next wanted L i p v1 v2 v3 v4 u w z y x r h hi0 hi hemitted

theorem outer_one_overflow_ten (q : Nat → Nat) (N : Nat)
    (ha : Admissible N q) (hp : nextColumns q N 0 = 1) :
    carry q N = 1 ∧ q 0 = 10 :=
  outer_one_forces_overflow_ten q N ha hp

/-- Shared genuine tenth-row selection; the imported physical API requires8 <= L. -/
theorem joined_tag_zero_ten_rows (t L : Nat)
    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat)
    (hjoined : Actual196AZeroTaggedClock.JoinedNine t L 0
      d e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (ht : 10 ≤ t) (hL : 8 ≤ L)
    (hhead : columnSum d L 0 = 16) :
    ∃ e10 : Nat → Nat,
      Canonical (orbit 196 (t-10)) e10 (L-3) ∧
      TenRows L (columnSum d L)
        (columnSum e1 L) (columnSum e2 L) (columnSum e3 L)
        (columnSum e4 L) (columnSum e5 (L-1))
        (columnSum e6 (L-2)) (columnSum e7 (L-2))
        (columnSum e8 (L-2)) (columnSum e9 (L-2))
        (columnSum e10 (L-3)) := by
  have rows := Actual196AZeroTaggedClock.joined_rows t L 0
    d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined hL hhead
  have hthree := hjoined.2
  obtain ⟨_hj,_he7,_he8,he9,_hc7,_hp7,_hsecond,_hc8,_hp8,_hc9,hp9,
    _hs7,_hs8,_hs9⟩ := hthree
  have h8 : eighthGrowth 0 = 0 := rfl
  have h9 : ninthGrowth 0 = 0 := rfl
  simp only [h8,h9,Nat.sub_zero] at he9 hp9
  obtain ⟨e10,K,he10,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns (t-6-3) (L-2) e9 (by omega) he9
  let p := columnSum d L
  let v1 := columnSum e1 L
  let v2 := columnSum e2 L
  let v3 := columnSum e3 L
  let v4 := columnSum e4 L
  let u := columnSum e5 (L-1)
  let w := columnSum e6 (L-2)
  let z := columnSum e7 (L-2)
  let y := columnSum e8 (L-2)
  let x := columnSum e9 (L-2)
  let r := columnSum e10 K
  change nextWidth r K = L-2 at hW
  change (∀ i, i < L-2 → nextColumns r K i = x i) at hcols
  have ha : Admissible K r := canonical_admissible _ _ _ he10
  have hp0 : nextColumns r K 0 = 1 :=
    (hcols 0 (by omega)).trans hp9.1
  obtain ⟨hc,hr0⟩ := outer_one_forces_overflow_ten r K ha hp0
  have hKL : K = L-3 := by
    have hw := hW
    simp only [nextWidth,hc,Nat.one_ne_zero,if_false] at hw
    omega
  subst K
  have hten : TenRows L p v1 v2 v3 v4 u w z y x r :=
    ⟨rows,ha,hc,hr0,hcols⟩
  refine ⟨e10, ?_, hten⟩
  have htime : t-6-3-1 = t-10 := by omega
  simpa only [htime] using he10

#print axioms tag_zero_no_seventh_nine_or_return
#print axioms joined_tag_zero_gap_le_three
#print axioms actual_A0_gap_le_four

end Actual196AZeroTenClockGapBound
