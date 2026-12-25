import P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalHistories

namespace P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalBounds
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev SeventhBounds (p : List Nat) (a : Nat) : Prop :=
  (p = [1,7,15,10,9,8] ∧ a ≤ 3) ∨
  (p = [1,7,15,10,9,9] ∧ a ≤ 9) ∨
  (p = [1,7,15,11,4,5] ∧ 3 ≤ a ∧ a ≤ 13) ∨
  (p = [1,7,15,11,4,6] ∧ 5 ≤ a ∧ a ≤ 14) ∨
  (p = [1,7,15,11,4,7] ∧ 6 ≤ a ∧ a ≤ 15)

private theorem terminal_case_bounds
    (ps : List (List Nat)) (allowed : List Nat)
    (hcase : (ps,allowed) ∈ FixedIncomingSeventhTerminalCuts.terminalCases)
    (a : Nat) (ha : a ∈ allowed) :
    SeventhBounds ps[ps.length-1]! a := by
  have checked : FixedIncomingSeventhTerminalCuts.terminalCases.all (fun row =>
      row.2.all (fun v => decide (SeventhBounds row.1[row.1.length-1]! v))) = true := by
    decide
  exact of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp checked) (ps,allowed) hcase)) a ha)

/-- A projection of the complete same-history Ten terminal theorem. -/
theorem actual196_ten_bounds
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (p s : List Nat) (zs : List (List Nat))
    (hp : (p,s,zs) ∈ FocusedTenIncomingDeepCases.currentCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    SeventhBounds p (columnSum d L 6) := by
  obtain ⟨_hL,_ht,_hUpper,_hLower,e,f,j,k,E,F,J,K,_he,_hf,_hj,_hk,_z,_options,
      _hselected,_hHistory,hOlder⟩ :=
    FocusedIncomingSeventhTerminalHistories.actual196_ten_history
      t d L hd hL p s zs hp hcurrent
  rcases hOlder with htwo | hfour
  · obtain ⟨_q,_r,c,C,_hcase,_hc,_hTwo,h,H,_allowed,_hh,_hpath,
        _hH,_hsource,_hch,_hCH,_hLH,_hclock,_hretained,sevenths,hterminal,hvalue⟩ := htwo
    exact terminal_case_bounds
      [wordPrefix (columnSum h H) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,p] sevenths hterminal (columnSum d L 6) hvalue
  · obtain ⟨_q,_r,_u,_v,a,b,c,A,B,C,_hcase,_ha,_hb,_hc,_hFour,
        h,H,_allowed,_hh,_hpath,_hH,_hsource,_hch,_hAH,_hLH,_hclock,_hretained,
        sevenths,hterminal,hvalue⟩ := hfour
    exact terminal_case_bounds
      [wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,p] sevenths hterminal (columnSum d L 6) hvalue

/-- A projection of the complete same-history Eleven terminal theorem. -/
theorem actual196_eleven_bounds
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (p s z : List Nat) (options : List (List Nat))
    (hp : (p,s,z,options) ∈ FocusedElevenIncomingClock0000111.focusedCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    SeventhBounds p (columnSum d L 6) := by
  obtain ⟨_hL,_ht,_hUpper,_hLower,h,a,b,c,e,f,j,k,H,A,B,C,E,F,J,K,
      _hh,_ha,_hb,_hc,_he,_hf,_hj,_hk,_hHistory,_q,_r,_u,_v,_allowed,
      _hcase,_hLifted,_hwidth,_hclock,_hretained,sevenths,hterminal,hvalue⟩ :=
    FocusedIncomingSeventhTerminalHistories.actual196_eleven_history
      t d L hd hL p s z options hp hcurrent
  have hbound := terminal_case_bounds
    [wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,wordPrefix (columnSum d L) 6] sevenths hterminal (columnSum d L 6) hvalue
  change SeventhBounds (wordPrefix (columnSum d L) 6) (columnSum d L 6) at hbound
  simpa only [hcurrent] using hbound

#print axioms actual196_ten_bounds
#print axioms actual196_eleven_bounds
end P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalBounds
