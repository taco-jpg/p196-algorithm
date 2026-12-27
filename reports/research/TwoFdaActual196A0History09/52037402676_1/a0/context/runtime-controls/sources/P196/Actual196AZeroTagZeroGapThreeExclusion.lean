import P196.Actual196AZeroTenClockGapBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
  OverflowCarryNormalization NormalizationBridge CarryHistory
  SevenColumnProjection Direct196Overflow
  Actual196AZeroTenClockGapBound

namespace Actual196AZeroTagZeroGapThreeExclusion

/-- The unique frame after five nine coefficients and the return at column6. -/
local instance certificateDecidable (i wanted : Nat)
    (s : Frame) (next : List Frame) : Decidable (Certificate i wanted s next) :=
  Actual196AZeroTenClockGapBound.certificateDecidable i wanted s next

attribute [local irreducible] Certificate

def returnFrame : Frame := ⟨9,0,1,⟨⟨0,1,1,0,1,0,1,0⟩,⟨1,0,0,1,0,0,0,0,0,1,1,0,0,1⟩⟩⟩

/-- All physical frames after the unrestricted next column. -/
def afterSeven : List Frame := [
  ⟨9,0,1,⟨⟨0,1,1,0,0,0,0,1⟩,⟨4,0,0,5,0,0,0,1,1,0,0,0,1,0⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,0,0,1⟩,⟨4,0,0,5,0,0,0,0,1,1,0,0,1,0⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,0,0,1⟩,⟨4,0,0,5,0,0,0,1,1,1,0,0,1,0⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,0,0,1⟩,⟨4,0,0,5,0,0,0,0,1,0,0,1,1,0⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,0,0,1⟩,⟨4,0,0,5,0,0,0,1,1,0,0,1,1,0⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,0,0,1⟩,⟨4,0,0,5,0,0,0,0,1,1,0,1,1,0⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,0,0,1⟩,⟨4,0,0,5,0,0,0,1,1,1,0,1,1,0⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,0,0,1⟩,⟨4,0,0,5,0,0,0,0,1,0,0,0,0,1⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,0,0,1⟩,⟨4,0,0,5,0,0,0,1,1,0,0,0,1,1⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,0,0,1⟩,⟨4,0,0,5,0,0,0,0,1,1,0,0,1,1⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,0,0,1⟩,⟨4,0,0,5,0,0,0,1,1,1,0,0,1,1⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,0,0,1⟩,⟨4,0,0,5,0,0,0,0,1,0,0,1,1,1⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,0,0,1⟩,⟨4,0,0,5,0,0,0,1,1,0,0,1,1,1⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,0,0,1⟩,⟨4,0,0,5,0,0,0,0,1,1,0,1,1,1⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,0,0,1⟩,⟨4,0,0,5,0,0,0,1,1,1,0,1,1,1⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,1,0,0⟩,⟨5,0,0,6,0,0,0,0,1,0,0,0,1,0⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,1,0,0⟩,⟨5,0,0,6,0,0,0,0,1,0,0,1,1,0⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,1,0,0⟩,⟨5,0,0,6,0,0,0,0,1,0,0,0,1,1⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,1,0,0⟩,⟨5,0,0,6,0,0,0,0,1,1,1,0,0,1⟩⟩⟩,
  ⟨9,0,1,⟨⟨0,1,1,0,0,1,0,0⟩,⟨5,0,0,6,0,0,0,0,1,0,0,1,1,1⟩⟩⟩]

private theorem return_certificate_0 :
    Certificate 6 16 ⟨7,0,0,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩⟩ [returnFrame] := by
  decide +kernel

private theorem return_certificate_1 :
    Certificate 6 16 ⟨16,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩⟩ [returnFrame] := by
  decide +kernel

private theorem after_certificate_0 :
    Certificate 7 0 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_1 :
    Certificate 7 1 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_2 :
    Certificate 7 2 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_3 :
    Certificate 7 3 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_4 :
    Certificate 7 4 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_5 :
    Certificate 7 5 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_6 :
    Certificate 7 6 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_7 :
    Certificate 7 7 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_8 :
    Certificate 7 8 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_9 :
    Certificate 7 9 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_10 :
    Certificate 7 10 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_11 :
    Certificate 7 11 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_12 :
    Certificate 7 12 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_13 :
    Certificate 7 13 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_14 :
    Certificate 7 14 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_15 :
    Certificate 7 15 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_16 :
    Certificate 7 16 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_17 :
    Certificate 7 17 returnFrame afterSeven := by
  decide +kernel

private theorem after_certificate_18 :
    Certificate 7 18 returnFrame afterSeven := by
  decide +kernel

/-- The upper four rows already forbid any eighth-column continuation. -/
def StopCertificate (s : Frame) : Prop :=
  ∀ a : Fin 19, ∀ br bx byy bz : Fin 2,
    if Guard s a.val br.val then
      Actual196AZeroTaggedClock.upperStep 0 8 s.inner.upper
        ((a.val+s.rLow)%10+(s.rPrev+br.val)%10)
        bx.val byy.val bz.val = none
    else True

private theorem stop_certificate_0 :
    StopCertificate ⟨9,0,1,⟨⟨0,1,1,0,0,0,0,1⟩,⟨4,0,0,5,0,0,0,1,1,1,0,1,1,1⟩⟩⟩ := by
  decide +kernel

private theorem stop_certificate_1 :
    StopCertificate ⟨9,0,1,⟨⟨0,1,1,0,0,1,0,0⟩,⟨5,0,0,6,0,0,0,0,1,0,0,1,1,1⟩⟩⟩ := by
  decide +kernel

private theorem six_step_output_bounded (wanted : Nat)
    (s t : Actual196AZeroSixClockGapBound.Frame)
    (x bw bu z4 z3 z2 z1 : Nat)
    (hstep : Actual196AZeroSixClockGapBound.step wanted s x
      bw bu z4 z3 z2 z1 = some t) : wanted ≤ 18 := by
  unfold Actual196AZeroSixClockGapBound.step at hstep
  split at hstep
  · rename_i hg
    rcases hg with ⟨_,_,_,_,_,_,_,_,_,_,hp⟩
    omega
  · cases hstep

/-- An unrestricted emitted coefficient is still the sum of two digits. -/
private theorem next_output_bounded (i wanted : Nat) (s t : Frame)
    (hn : Next i wanted s t) : wanted ≤ 18 := by
  obtain ⟨a,br,bx,byy,bz,bw,bu,z4,z3,z2,z1,hstep⟩ := hn
  by_cases hg : Guard s a.val br.val
  · cases hu : Actual196AZeroTaggedClock.upperStep 0 i s.inner.upper
        ((a.val+s.rLow)%10+(s.rPrev+br.val)%10)
        bx.val byy.val bz.val with
    | none =>
        have hbad : (none : Option Frame) = some t := by
          simpa only [Actual196AZeroTenClockGapBound.step,if_pos hg,
            Actual196AZeroTaggedClock.step,hu] using hstep
        cases hbad
    | some pair =>
        obtain ⟨w,_upper⟩ := pair
        cases hb : Actual196AZeroSixClockGapBound.step wanted s.inner.base w
            bw.val bu.val z4.val z3.val z2.val z1.val with
        | none =>
            have hbad : (none : Option Frame) = some t := by
              simpa only [Actual196AZeroTenClockGapBound.step,if_pos hg,
                Actual196AZeroTaggedClock.step,hu,hb] using hstep
            cases hbad
        | some base =>
            exact six_step_output_bounded wanted s.inner.base base w
              bw.val bu.val z4.val z3.val z2.val z1.val hb
  · have hbad : (none : Option Frame) = some t := by
      simpa only [Actual196AZeroTenClockGapBound.step,if_neg hg] using hstep
    cases hbad

private theorem return_is_unique (s t : Frame)
    (hs : s ∈ level 5) (hn : Next 6 16 s t) : t = returnFrame := by
  have hc : Certificate 6 16 s [returnFrame] := by
    simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with h | h
    · subst s
      exact return_certificate_0
    · subst s
      exact return_certificate_1
  have hm := ten_certificate_mem 6 16 s t [returnFrame] hc hn
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using hm

private theorem after_certificate (wanted : Nat) (hw : wanted ≤ 18) :
    Certificate 7 wanted returnFrame afterSeven := by
  have hcases : wanted = 0 ∨ wanted = 1 ∨ wanted = 2 ∨ wanted = 3 ∨ wanted = 4 ∨ wanted = 5 ∨ wanted = 6 ∨ wanted = 7 ∨ wanted = 8 ∨ wanted = 9 ∨ wanted = 10 ∨ wanted = 11 ∨ wanted = 12 ∨ wanted = 13 ∨ wanted = 14 ∨ wanted = 15 ∨ wanted = 16 ∨ wanted = 17 ∨ wanted = 18 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst wanted
  · exact after_certificate_0
  · exact after_certificate_1
  · exact after_certificate_2
  · exact after_certificate_3
  · exact after_certificate_4
  · exact after_certificate_5
  · exact after_certificate_6
  · exact after_certificate_7
  · exact after_certificate_8
  · exact after_certificate_9
  · exact after_certificate_10
  · exact after_certificate_11
  · exact after_certificate_12
  · exact after_certificate_13
  · exact after_certificate_14
  · exact after_certificate_15
  · exact after_certificate_16
  · exact after_certificate_17
  · exact after_certificate_18

private theorem after_stopped (s : Frame) (hs : s ∈ afterSeven) :
    StopCertificate s := by
  simp only [afterSeven,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst s
  · exact stop_certificate_0
  · exact stop_certificate_0
  · exact stop_certificate_0
  · exact stop_certificate_0
  · exact stop_certificate_0
  · exact stop_certificate_0
  · exact stop_certificate_0
  · exact stop_certificate_0
  · exact stop_certificate_0
  · exact stop_certificate_0
  · exact stop_certificate_0
  · exact stop_certificate_0
  · exact stop_certificate_0
  · exact stop_certificate_0
  · exact stop_certificate_0
  · exact stop_certificate_1
  · exact stop_certificate_1
  · exact stop_certificate_1
  · exact stop_certificate_1
  · exact stop_certificate_1

private theorem stopped_has_no_next (wanted : Nat) (s t : Frame)
    (hs : StopCertificate s) (hn : Next 8 wanted s t) : False := by
  obtain ⟨a,br,bx,byy,bz,bw,bu,z4,z3,z2,z1,hstep⟩ := hn
  have hu := hs a br bx byy bz
  by_cases hg : Guard s a.val br.val
  · simp only [if_pos hg] at hu
    have hbad : (none : Option Frame) = some t := by
      simpa only [Actual196AZeroTenClockGapBound.step,if_pos hg,
        Actual196AZeroTaggedClock.step,hu] using hstep
    cases hbad
  · have hbad : (none : Option Frame) = some t := by
      simpa only [Actual196AZeroTenClockGapBound.step,if_neg hg] using hstep
    cases hbad

private theorem no_gap_three_path (f : Nat → Frame)
    (wanted7 wanted8 : Nat) (h0 : f 0 = initial)
    (hnines : ∀ n, n < 5 → Next (n+1) 9 (f n) (f (n+1)))
    (hreturn : Next 6 16 (f 5) (f 6))
    (hseven : Next 7 wanted7 (f 6) (f 7))
    (height : Next 8 wanted8 (f 7) (f 8)) : False := by
  have hmem : ∀ n, n ≤ 5 → f n ∈ level n := by
    intro n
    induction n with
    | zero =>
        intro _hn
        simpa only [h0] using
          (show initial ∈ level 0 from by decide +kernel)
    | succ n ih =>
        intro hn
        exact ten_next_mem n (by omega) (f n) (f (n+1))
          (ih (by omega)) (hnines n (by omega))
  have hsix : f 6 = returnFrame :=
    return_is_unique (f 5) (f 6) (hmem 5 (by decide)) hreturn
  have hseven' : Next 7 wanted7 returnFrame (f 7) := by
    simpa only [hsix] using hseven
  have hw : wanted7 ≤ 18 :=
    next_output_bounded 7 wanted7 returnFrame (f 7) hseven'
  have hpost : f 7 ∈ afterSeven :=
    ten_certificate_mem 7 wanted7 returnFrame (f 7) afterSeven
      (after_certificate wanted7 hw) hseven'
  exact stopped_has_no_next wanted8 (f 7) (f 8)
    (after_stopped (f 7) hpost) height

/-- No output restriction is placed on the two columns after the return. -/
theorem ten_rows_no_gap_three (L : Nat)
    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)
    (h : TenRows L p v1 v2 v3 v4 u w z y x r) (hL : 12 ≤ L)
    (hnines : ∀ i, 1 ≤ i → i ≤ 5 → p i = 9)
    (hreturn : p 6 = 16) : False := by
  apply no_gap_three_path
    (fun n => physicalFrame L (n+1) v1 v2 v3 v4 u w z y x r)
    (p 7) (p 8)
  · exact ten_physical_initial L p v1 v2 v3 v4 u w z y x r h
  · intro n hn
    exact ten_physical_next 9 L (n+1) p v1 v2 v3 v4 u w z y x r h
      (by omega) (by omega) (hnines (n+1) (by omega) (by omega))
  · exact ten_physical_next 16 L 6 p v1 v2 v3 v4 u w z y x r h
      (by decide) (by omega) hreturn
  · exact ten_physical_next (p 7) L 7 p v1 v2 v3 v4 u w z y x r h
      (by decide) (by omega) rfl
  · exact ten_physical_next (p 8) L 8 p v1 v2 v3 v4 u w z y x r h
      (by decide) (by omega) rfl

/-- The finite contradiction retains the exact same actual nine-row history. -/
theorem joined_tag_zero_gap_three_impossible (t L : Nat)
    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat)
    (hjoined : Actual196AZeroTaggedClock.JoinedNine t L 0
      d e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (ht : 10 ≤ t) (hL : 12 ≤ L)
    (hhead : columnSum d L 0 = 16)
    (hnines : ∀ i, 1 ≤ i → i ≤ 5 → columnSum d L i = 9)
    (hreturn : columnSum d L 6 = 16) : False := by
  obtain ⟨e10,_hcan10,hrows⟩ := joined_tag_zero_ten_rows t L
    d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined ht (by omega) hhead
  exact ten_rows_no_gap_three L (columnSum d L)
    (columnSum e1 L) (columnSum e2 L) (columnSum e3 L)
    (columnSum e4 L) (columnSum e5 (L-1))
    (columnSum e6 (L-2)) (columnSum e7 (L-2))
    (columnSum e8 (L-2)) (columnSum e9 (L-2))
    (columnSum e10 (L-3)) hrows hL hnines hreturn

/-- This sharpens the prior tag0 bound using the same actual witnesses. -/
theorem joined_tag_zero_gap_le_two (t L m : Nat)
    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat)
    (hjoined : Actual196AZeroTaggedClock.JoinedNine t L 0
      d e1 e2 e3 e4 e5 e6 e7 e8 e9)
    (ht : 10 ≤ t) (hm : 1 ≤ m) (hwide : 2*m+7 ≤ L)
    (hhead : columnSum d L 0 = 16)
    (hnines : ∀ i, 1 ≤ i → i < m+3 → columnSum d L i = 9)
    (htail : columnSum d L (m+3) = 16) : m ≤ 2 := by
  have hbound := joined_tag_zero_gap_le_three t L m
    d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined ht hm hwide hhead hnines htail
  apply Classical.byContradiction
  intro hnot
  have hm3 : m = 3 := by omega
  subst m
  exact joined_tag_zero_gap_three_impossible t L
    d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined ht (by omega) hhead
    (fun i hi hi5 => hnines i hi (by omega))
    (by simpa only [Nat.reduceAdd] using htail)

#print axioms ten_rows_no_gap_three
#print axioms joined_tag_zero_gap_three_impossible
#print axioms joined_tag_zero_gap_le_two

end Actual196AZeroTagZeroGapThreeExclusion
