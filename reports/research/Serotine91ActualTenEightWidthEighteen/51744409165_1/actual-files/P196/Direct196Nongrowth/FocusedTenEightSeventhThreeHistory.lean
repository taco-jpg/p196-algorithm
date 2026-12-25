import P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalHistories

namespace P196.Direct196Nongrowth.FocusedTenEightSeventhThreeHistory
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def selectedHistories : List (List (List Nat)) := [[[10,2,8,5,5,8],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[[10,2,8,5,5,17],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[[10,11,8,5,5,8],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[[10,11,8,5,5,17],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[[10,11,8,5,14,8],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[[10,11,8,5,14,17],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[[10,2,8,14,15,9],[1,3,10,13,11,5],[2,7,1,8,3,12],[4,14,2,16,7,4],[9,8,6,12,15,9],[18,16,13,5,11,9],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[[10,11,8,5,15,9],[1,3,10,13,11,5],[2,7,1,8,3,12],[4,14,2,16,7,4],[9,8,6,12,15,9],[18,16,13,5,11,9],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]]]

theorem checked_projection :
    FixedIncomingSeventhTerminalCuts.terminalCases.all (fun row =>
      decide (row.1[row.1.length-1]! = [1,7,15,10,9,8] →
        3 ∈ row.2 → row.1 ∈ selectedHistories)) = true := by
  decide

private theorem terminal_case_projection
    (ps : List (List Nat)) (allowed : List Nat)
    (hcase : (ps,allowed) ∈ FixedIncomingSeventhTerminalCuts.terminalCases)
    (hlast : ps[ps.length-1]! = [1,7,15,10,9,8])
    (hthree : 3 ∈ allowed) : ps ∈ selectedHistories := by
  have hchecked := of_decide_eq_true
    ((List.all_eq_true.mp checked_projection) (ps,allowed) hcase)
  exact hchecked hlast hthree

private theorem selected_length
    (ps : List (List Nat)) (hp : ps ∈ selectedHistories) :
    ps.length = 9 := by
  have checked : selectedHistories.all
      (fun qs => decide (qs.length = 9)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp checked) ps hp)

abbrev RefinedOlderHistory (t : Nat) (e f j k : Nat → Nat)
    (E F J K L : Nat) (p : List Nat) (currentSeventh : Nat) : Prop :=
  (∃ (q r u v : List Nat) (a b c : Nat → Nat) (A B C : Nat),
    (wordPrefix (columnSum f F) 5,q,r,u,v) ∈ FocusedTenOlderRows.fourCases ∧
    Canonical (orbit 196 (t-7)) a A ∧ Canonical (orbit 196 (t-6)) b B ∧
    Canonical (orbit 196 (t-5)) c C ∧
    FocusedTenOlderRows.FourHistory a b c e A B C E F q r u v ∧
    ∃ (h : Nat → Nat) (H : Nat) (allowed : List (List Nat)),
      Canonical (orbit 196 (t-8)) h H ∧
      (wordPrefix (columnSum f F) 6,wordPrefix (columnSum e E) 6,
        wordPrefix (columnSum c C) 6,wordPrefix (columnSum b B) 6,
        wordPrefix (columnSum a A) 6,allowed) ∈ FocusedTenIncomingSixHistories.fourLiftedCases ∧
      6 ≤ H ∧ wordPrefix (columnSum h H) 6 ∈ allowed ∧
      carry (columnSum h H) H = 1 ∧ A = H+1 ∧ L = H+4 ∧
      [carry (columnSum h H) H,carry (columnSum a A) A,
        carry (columnSum b B) B,carry (columnSum c C) C,
        carry (columnSum e E) E,carry (columnSum f F) F,
        carry (columnSum j J) J,carry (columnSum k K) K] = [1,0,0,0,0,1,1,1] ∧
      [wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,p] ∈ FixedIncomingSevenLiftCuts.retainedHistories ∧
      ∃ sevenths : List Nat,
        ([wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,p],sevenths) ∈ FixedIncomingSeventhTerminalCuts.terminalCases ∧
        currentSeventh ∈ sevenths ∧
        [wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,p] ∈ selectedHistories)

/-- The current seventh value three retains exactly eight SAME nine-row histories. -/
theorem actual196_history
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 6 = [1,7,15,10,9,8])
    (hthree : columnSum d L 6 = 3) :
    14 ≤ L ∧ 21 ≤ t ∧ 2*L ≤ t+7 ∧ t+20 ≤ 4*L ∧
    ∃ (e f j k : Nat → Nat) (E F J K : Nat),
      Canonical (orbit 196 (t-4)) e E ∧ Canonical (orbit 196 (t-3)) f F ∧
      Canonical (orbit 196 (t-2)) j J ∧ Canonical (orbit 196 (t-1)) k K ∧
      ∃ (z : List Nat) (options : List (List Nat)),
        ([1,7,15,10,9,8],[10,6,9,1,17,9],z,options) ∈
          FocusedTenIncomingDeepCases.focusedCases ∧
        FocusedTenIncomingDeepCases.History e f j k E F J K L
          [10,6,9,1,17,9] z options ∧
        RefinedOlderHistory t e f j k E F J K L
          [1,7,15,10,9,8] (columnSum d L 6) := by
  obtain ⟨hL14,ht21,hUpper,hLower,e,f,j,k,E,F,J,K,he,hf,hj,hk,
      z,options,hcase,hHistory,hOlder⟩ :=
    FocusedIncomingSeventhTerminalHistories.actual196_ten_history
      t d L hd hL [1,7,15,10,9,8] [10,6,9,1,17,9]
      [[9,16,11,9,7,2],[9,16,11,9,7,11]] (by decide) hcurrent
  refine ⟨hL14,ht21,hUpper,hLower,e,f,j,k,E,F,J,K,he,hf,hj,hk,
    z,options,hcase,hHistory,?_⟩
  rcases hOlder with htwo | hfour
  · obtain ⟨_q,_r,c,C,_hcase,_hc,_hTwo,h,H,_allowed,_hh,_hpath,
        _hH,_hsource,_hcarry,_hCH,_hLH,_hclock,_hretained,
        sevenths,hterminal,hvalue⟩ := htwo
    have hthreeMem : 3 ∈ sevenths := by
      simpa only [hthree] using hvalue
    have hkeep := terminal_case_projection
      [wordPrefix (columnSum h H) 6,wordPrefix (columnSum c C) 6,
        wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,
        wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,
        [1,7,15,10,9,8]] sevenths hterminal (by rfl) hthreeMem
    have hlen := selected_length _ hkeep
    change 7 = 9 at hlen
    omega
  · obtain ⟨q,r,u,v,a,b,c,A,B,C,hfourCase,ha,hb,hc,hFour,
        h,H,allowed,hh,hpath,hH,hsource,hcarry,hAH,hLH,hclock,
        hretained,sevenths,hterminal,hvalue⟩ := hfour
    refine ⟨q,r,u,v,a,b,c,A,B,C,hfourCase,ha,hb,hc,hFour,
      h,H,allowed,hh,hpath,hH,hsource,hcarry,hAH,hLH,hclock,
      hretained,sevenths,hterminal,hvalue,?_⟩
    have hthreeMem : 3 ∈ sevenths := by
      simpa only [hthree] using hvalue
    exact terminal_case_projection
      [wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,
        wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,
        wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,
        wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,
        [1,7,15,10,9,8]] sevenths hterminal (by rfl) hthreeMem

#print axioms checked_projection
#print axioms actual196_history
end P196.Direct196Nongrowth.FocusedTenEightSeventhThreeHistory
