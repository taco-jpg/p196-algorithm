import P196.Direct196Nongrowth.FocusedTenEightSeventhThreeHistory
import P196.Direct196Nongrowth.TenEightSeventhPredecessorNecessities

namespace P196.Direct196Nongrowth.ActualTenEightWidthSixteen
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

/-- No extra age, width, clock or palindrome premise is added to the
actual history statement with current seventh coefficient three. -/
theorem actual196_ten_eight_seventh_three_width
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 6 = [1,7,15,10,9,8])
    (hthree : columnSum d L 6 = 3) : 16 ≤ L := by
  obtain ⟨hL14,ht21,_hUpper,_hLower,e,f,j,k,E,F,J,K,
      _he,_hf,hj,hk,z,options,_hcase,hHistory,hOlder⟩ :=
    FocusedTenEightSeventhThreeHistory.actual196_history
      t d L hd hL hcurrent hthree
  have hjPrefix : wordPrefix (columnSum j J) 6 = [9,16,11,9,7,2] := by
    obtain ⟨_q,_r,_u,_v,a,b,c,A,B,C,_hfourCase,_ha,_hb,_hc,_hFour,
      h,H,_allowed,_hh,_hpath,_hH,_hsource,_hcarry,_hAH,_hLH,_hclock,
      _hretained,_sevenths,_hterminal,_hvalue,hselected⟩ := hOlder
    have hchecked : FocusedTenEightSeventhThreeHistory.selectedHistories.all
        (fun ps => decide (ps[6]! = [9,16,11,9,7,2])) = true := by
      decide
    have hp := of_decide_eq_true ((List.all_eq_true.mp hchecked)
      [wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,
       wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,
       wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,
       wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,
       [1,7,15,10,9,8]] hselected)
    exact hp
  have hnumeric : 12 ≤ J ∧ 7 ≤ K ∧ L = J+2 ∧
      wordPrefix (columnSum k K) 6 = [10,6,9,1,17,9] := by
    rcases hHistory with ⟨_hE6,_hF6,_hJ6,_hK6,_he0,_hf0,_hpF,_hjZ,
      hpk,_hEF,hJF,hKF,hLF,_hcarryE,_hcarryF,_hcarryJ,_hcarryK,_hcarryEm⟩
    exact ⟨by omega,by omega,by omega,hpk⟩
  obtain ⟨hJ12,hK7,hwidth,hpk⟩ := hnumeric
  have hstepj : step (orbit 196 (t-2)) = orbit 196 (t-1) := by
    have ht : t-2+1 = t-1 := by omega
    calc
      step (orbit 196 (t-2)) = orbit 196 (t-2+1) := rfl
      _ = orbit 196 (t-1) := congrArg (orbit 196) ht
  have hstepk : step (orbit 196 (t-1)) = orbit 196 t := by
    have ht : t-1+1 = t := by omega
    calc
      step (orbit 196 (t-1)) = orbit 196 (t-1+1) := rfl
      _ = orbit 196 t := congrArg (orbit 196) ht
  have hk' : Canonical (step (orbit 196 (t-2))) k K := by
    simpa only [hstepj] using hk
  have hd' : Canonical (step (step (orbit 196 (t-2)))) d L := by
    simpa only [hstepj,hstepk] using hd
  have hresult := TenEightSeventhPredecessorNecessities.numeric_three_row_width
    (orbit 196 (t-2)) j k d J K L hj hk' hd' hJ12 hK7 (by omega)
    hwidth hjPrefix hpk hcurrent hthree
  exact hresult.2.1

#print axioms actual196_ten_eight_seventh_three_width
end P196.Direct196Nongrowth.ActualTenEightWidthSixteen
