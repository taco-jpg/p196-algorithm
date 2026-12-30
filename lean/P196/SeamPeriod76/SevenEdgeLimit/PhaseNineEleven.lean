import P196.SeamPeriod76.TerminalFiveFourEdgeChain.PhaseNine

/-! Transfer the already proved phase9 source family through equality of
the complete original frame data. No source normalization is repeated. -/
namespace N76FlexibleCaps.FrameTransport

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

theorem actual_frame9_eq11 : actualFrame 9 = actualFrame 11 := by
  calc
    actualFrame 9 = frames.getD 9 (actualFrame 0) := frames_checked ⟨9, by decide⟩
    _ = frames.getD 11 (actualFrame 0) := by decide +kernel
    _ = actualFrame 11 := (frames_checked ⟨11, by decide⟩).symm

private theorem window9_iff11 (Q Z : List Nat) (hQ : ∀ v ∈ Q, v ≤ 18) :
    windowCondition 9 Q Z ↔ windowCondition 11 Q Z := by
  have hf := actual_frame9_eq11
  have hli : lowInlet 9 = lowInlet 11 := congrArg Frame.lowIn hf
  have hhi : highInlet 9 0 = highInlet 11 0 := congrArg Frame.highIn hf
  have hln : seamLow 9 Q = seamLow 11 Q :=
    congrArg (fun c => norm 10 Q c) hli
  have hhn : seamHigh 9 Q = seamHigh 11 Q :=
    congrArg (fun c => norm 10 Q.reverse c) hhi
  have hl0 : lowHead 9 0 = lowHead 11 0 := congrArg Frame.lowHead0 hf
  have hl1 : lowHead 9 1 = lowHead 11 1 := congrArg Frame.lowHead1 hf
  have hh0 : highLeft 9 0 = highLeft 11 0 := congrArg Frame.highLeft0 hf
  have hh1 : highLeft 9 1 = highLeft 11 1 := congrArg Frame.highLeft1 hf
  have hr0 : highRight 9 0 = highRight 11 0 := congrArg Frame.highRight0 hf
  have hr1 : highRight 9 1 = highRight 11 1 := congrArg Frame.highRight1 hf
  have htl : targetLeft 9 = targetLeft 11 := congrArg Frame.targetLeft hf
  have htr : targetRight 9 = targetRight 11 := congrArg Frame.targetRight hf
  have hp0 : prefixMatches 9 0 ↔ prefixMatches 11 0 :=
    decide_eq_decide.mp (congrArg Frame.prefix0 hf)
  have hp1 : prefixMatches 9 1 ↔ prefixMatches 11 1 :=
    decide_eq_decide.mp (congrArg Frame.prefix1 hf)
  have hs0 : suffixMatches 9 0 ↔ suffixMatches 11 0 :=
    decide_eq_decide.mp (congrArg Frame.suffix0 hf)
  have hs1 : suffixMatches 9 1 ↔ suffixMatches 11 1 :=
    decide_eq_decide.mp (congrArg Frame.suffix1 hf)
  have hlb := seamLow_exit_le 9 Q hQ
  have hhb := seamHigh_exit_le 9 Q hQ
  have hl : (seamLow 9 Q).2 = 0 ∨ (seamLow 9 Q).2 = 1 := by omega
  have hh : (seamHigh 9 Q).2 = 0 ∨ (seamHigh 9 Q).2 = 1 := by omega
  rcases hl with hl | hl <;> rcases hh with hh | hh
  all_goals
    simp only [windowCondition, ← hln, ← hhn, hl, hh, middleOut, targetMiddle,
      hl0, hl1, hh0, hh1, hr0, hr1, htl, htr, hp0, hp1, hs0, hs1]

/-- An accepted original phase9 edge transfers with its same complete source
and target. No seam-width or separately selected carry premise is required. -/
theorem phase9_to11_original (Q Z : List Nat)
    (h9 : mwedgeOK 10 (localEdge 9 Q Z) = true) :
    mwedgeOK 10 (localEdge 11 Q Z) = true := by
  have hQ := ((accepted_iff_nextSeam 9 (by decide) Q Z).mp h9).1.1
  apply (localEdge_iff_window_variable 11 (by decide) Q Z hQ).mpr
  exact (window9_iff11 Q Z hQ).mp
    ((localEdge_iff_window_variable 9 (by decide) Q Z hQ).mp h9)

/-- Reuse phase9_head_tail_accepted verbatim through the original-checker
transport. The target remains its complete actual oddNineOut word. -/
theorem phase11_head_tail_accepted (h z : Nat) (D : List Nat)
    (hh0 : 10 ≤ h) (hh1 : h ≤ 18) (hz : z ≤ 8)
    (hD : ∀ x ∈ D, x ≤ 18) :
    mwedgeOK 10 (localEdge 11 (h :: (D ++ [z]))
      (oddNineOut (h :: (D ++ [z])))) = true :=
  phase9_to11_original _ _ (phase9_head_tail_accepted h z D hh0 hh1 hz hD)

#print axioms actual_frame9_eq11
#print axioms phase9_to11_original
#print axioms phase11_head_tail_accepted

end N76FlexibleCaps.FrameTransport
