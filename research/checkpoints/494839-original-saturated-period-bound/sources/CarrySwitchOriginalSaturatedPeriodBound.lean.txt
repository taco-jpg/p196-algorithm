import P196.CarrySwitchOriginalSingleStockCertificate
import P196.CarrySwitchOriginal196PeriodParity
import P196.SaturatedProfile.WholeWordBridge

/-! A supplied full Candidate return preserves the actual three-column
prefix once every unbounded run has reserve three. The existing original
whole-word saturation theorem then forces eight to divide a half-density
period. In particular, a supplied nondepleting period cannot be four;
the literal196 parity theorem strengthens the necessary lower bound to six.
All conclusions retain the SAME actual starting row n and true center.
No ActualProfile, low-switch bound, scalar-color classification, or initial
certificate is assumed or asserted.
The imported saturation theorem is reused without reproof. Its historical
qualification remains separate from this new source-only attachment.
SOURCE_ONLY_UNCOMPILED. -/
namespace N152CarrySeparation.CarrySwitchOriginalSaturatedPeriodBound

open FoldedDecimal OverflowCarryNormalization
open PaperThreeRun
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchPhysicalWindows
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor (markedPattern)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow
  (Realizes CommonWindow realizes_downward)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchOriginalProfileGrowth
open N152CarrySeparation.CarrySwitchStockCycleReturns (cycleStockShift)
open N152CarrySeparation.CarrySwitchOriginalSuppliedPeriodicTail
  (supplied_nondepleting_tail)
open N152CarrySeparation.CarrySwitchOriginalSingleStockCertificate
  (supplied_nondepleting_period_growth)
open N152CarrySeparation.CarrySwitchOriginal196PeriodParity
  (decimal196_supplied_period_even)
open N152CarrySeparation.CarrySwitchGlobalRank
  (infiniteRank infiniteRank_positive_iff)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)
open P196.Agent4.WholeWord (prefix3 actual_saturated_prefix_return)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/- Literal private access adapter from the admitted SuppliedPeriodicTail
6e6075f9618f74c69e5eda6b980e9616bce89e2c. Its earlier credits are retained. -/
private theorem realizes_fits (q : Nat → Nat) (L threshold : Nat)
    (c : Candidate) (K n : Nat) (h : Realizes q L threshold c K n) :
    Fits K (markedPattern c.1.1 c.2) (actualRuns q L n) := by
  rcases h with ⟨hControl,hFit⟩
  change threshold+12≤n ∧ (actualRuns q L n).map Prod.fst=c.1.1 ∧
    centerWord (rows q L n) (fullWidth q L n)=c.1.2 at hControl
  have hLength : (actualRuns q L n).length=c.1.1.length := by
    have hl := congrArg List.length hControl.2.1
    simpa only [List.length_map] using hl
  apply fits_of_getD
  · simpa only [markedPattern,List.length_ofFn] using hLength.symm
  · intro i hi
    have hiP : i<c.1.1.length := by
      simpa only [markedPattern,List.length_ofFn] using hi
    have hiR : i<(actualRuns q L n).length := by omega
    have hiMap : i<((actualRuns q L n).map Prod.fst).length := by
      simpa only [List.length_map] using hiR
    have hGet : (markedPattern c.1.1 c.2).getD i (0,none) =
        (c.1.1[i],c.2 ⟨i,hiP⟩) := by
      rw [getD_at _ i _ hi]
      simp only [markedPattern,List.getElem_ofFn]
      change (c.1.1[i],c.2 ⟨i,hiP⟩)=(c.1.1[i],c.2 ⟨i,hiP⟩)
      rfl
    rw [hGet]
    refine ⟨?_,hFit ⟨i,hiP⟩⟩
    have hh := congrArg (fun xs : List Nat => xs.getD i 0) hControl.2.1
    change ((actualRuns q L n).map Prod.fst).getD i 0=c.1.1.getD i 0 at hh
    rw [getD_at _ i 0 hiMap,getD_at _ i 0 hiP,List.getElem_map] at hh
    rw [getD_at _ i (0,0) hiR]
    exact hh.symm


private theorem replicate_append_getD (a n : Nat) (xs : List Nat) (i : Nat) :
    (List.replicate n a ++ xs).getD i 0 =
      if i<n then a else xs.getD (i-n) 0 := by
  induction n generalizing i with
  | zero =>
      simp only [List.replicate_zero,List.nil_append,
        Nat.not_lt_zero,if_false,Nat.sub_zero]
  | succ n ih =>
      cases i with
      | zero =>
          simp only [List.replicate_succ,List.cons_append,List.getD_cons_zero,
            Nat.zero_lt_succ,if_true]
      | succ i =>
          simpa only [List.replicate_succ,List.cons_append,List.getD_cons_succ,
            Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub] using ih i

/-- Only the first K letters are read. Finite coordinates remain exact;
each infinite coordinate covers the entire remaining observation. -/
private theorem fits_expanded_prefix (K : Nat) (ps : List MarkedRun)
    (rs ss : List Run) (hR : Fits K ps rs) (hS : Fits K ps ss)
    (i : Nat) (hi : i<K) :
    (expand rs).getD i 0=(expand ss).getD i 0 := by
  induction ps generalizing rs ss i with
  | nil =>
      cases rs with
      | nil =>
          cases ss with
          | nil => rfl
          | cons s ss => exact False.elim hS
      | cons r rs => exact False.elim hR
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      cases rs with
      | nil => exact False.elim hR
      | cons r rs =>
          rcases r with ⟨b,n⟩
          cases ss with
          | nil => exact False.elim hS
          | cons s ss =>
              rcases s with ⟨d,m⟩
              have hb : a=b := hR.1
              have hd : a=d := hS.1
              subst b
              subst d
              cases o with
              | none =>
                  have hn : K≤n := hR.2.1
                  have hm : K≤m := hS.2.1
                  simp only [expand,replicate_append_getD,
                    if_pos (show i<n by omega),if_pos (show i<m by omega)]
              | some v =>
                  have hn : n=v := hR.2.1
                  have hm : m=v := hS.2.1
                  subst n
                  subst m
                  simp only [expand,replicate_append_getD]
                  by_cases hiv : i<v
                  · simp only [if_pos hiv]
                  · simp only [if_neg hiv]
                    exact ih rs ss hR.2.2 hS.2.2 (i-v) (by omega)

private theorem run_length_le_expansion_length
    (rs : List Run) (i : Nat) (hi : i<rs.length) :
    (rs.getD i (0,0)).2≤(expand rs).length := by
  induction rs generalizing i with
  | nil =>
      simp only [List.length_nil] at hi
      omega
  | cons r rs ih =>
      rcases r with ⟨a,n⟩
      cases i with
      | zero =>
          simp only [List.getD_cons_zero,expand,List.length_append,
            List.length_replicate]
          omega
      | succ i =>
          have ht := ih i (by
            simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hi)
          simp only [List.getD_cons_succ,expand,List.length_append,
            List.length_replicate]
          omega

private theorem realizes_halfWidth_lower
    (q : Nat → Nat) (L threshold : Nat) (c : Candidate) (K n : Nat)
    (hRank : 0<N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank c)
    (hReal : Realizes q L threshold c K n) : K≤halfWidth q L n := by
  change 0<infiniteRank c.1.1.length c.2 at hRank
  obtain ⟨i,hiNone⟩ := (infiniteRank_positive_iff _ _).mp hRank
  have hLower := hReal.2 i
  rw [hiNone] at hLower
  change K≤((actualRuns q L n).getD i.val (0,0)).2 at hLower
  have hLength : (actualRuns q L n).length=c.1.1.length := by
    have h := congrArg List.length hReal.1.2.1
    simpa only [List.length_map] using h
  have hi : i.val<(actualRuns q L n).length := by
    rw [hLength]
    exact i.isLt
  have hRun := run_length_le_expansion_length (actualRuns q L n) i.val hi
  have hExpand : (expand (actualRuns q L n)).length=halfWidth q L n := by
    unfold actualRuns
    rw [(reducedRuns_spec (halfWord (rows q L n) (fullWidth q L n))).2]
    simp only [halfWord,coefficientWord,List.length_ofFn,halfWidth]
  rw [hExpand] at hRun
  exact Nat.le_trans hLower hRun

private theorem actual_expansion_getD
    (q : Nat → Nat) (L n i : Nat) (hi : i<halfWidth q L n) :
    (expand (actualRuns q L n)).getD i 0=rows q L n i := by
  have he : expand (actualRuns q L n)=
      halfWord (rows q L n) (fullWidth q L n) :=
    (reducedRuns_spec (halfWord (rows q L n) (fullWidth q L n))).2
  rw [he]
  have hw : i<(halfWord (rows q L n) (fullWidth q L n)).length := by
    simpa only [halfWord,coefficientWord,List.length_ofFn,halfWidth] using hi
  rw [getD_at _ i 0 hw]
  simp only [halfWord,coefficientWord,List.getElem_ofFn]

private theorem realizes_prefix3
    (q : Nat → Nat) (L threshold : Nat) (c : Candidate) (n m : Nat)
    (hN : Realizes q L threshold c 3 n)
    (hM : Realizes q L threshold c 3 m)
    (hWN : 3≤halfWidth q L n) (hWM : 3≤halfWidth q L m) :
    prefix3 (rows q L m)=prefix3 (rows q L n) := by
  have hfN := realizes_fits q L threshold c 3 n hN
  have hfM := realizes_fits q L threshold c 3 m hM
  have he (i : Nat) (hi : i<3) : rows q L m i=rows q L n i := by
    have h := fits_expanded_prefix 3 (markedPattern c.1.1 c.2)
      (actualRuns q L m) (actualRuns q L n) hfM hfN i hi
    rw [actual_expansion_getD q L m i (by omega),
      actual_expansion_getD q L n i (by omega)] at h
    exact h
  unfold prefix3
  rw [he 0 (by decide),he 1 (by decide),he 2 (by decide)]

/-- At half-growth density, a supplied nondepleting full-profile period
inherits the existing actual three-column divisibility obstruction. -/
theorem supplied_saturated_period_divisible_eight
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n)
    (hSaturated : 2*profileGrowthCount c p=p) : p%8=0 := by
  have hRank := (supplied_nondepleting_period_growth
    q L threshold ha c p hp hReturn hNonnegative n hStart).1
  have hTail := supplied_nondepleting_tail
    q L threshold ha c p hp hReturn hNonnegative n hStart
  have hStart3 : Realizes q L threshold c 3 n :=
    realizes_downward q L threshold c 3 (2*p+3) n (by omega) hStart
  have hEnd : Realizes q L threshold c 3 (n+p) := by
    simpa only [hReturn] using hTail.2.1 p
  have hWN := realizes_halfWidth_lower q L threshold c 3 n hRank hStart3
  have hWM := realizes_halfWidth_lower q L threshold c 3 (n+p) hRank hEnd
  have hPrefix := realizes_prefix3 q L threshold c n (n+p)
    hStart3 hEnd hWN hWM
  have hDrift := common_window_width_drift
    q L threshold ha c p 3 n (fun j _ => hTail.2.1 j)
  have hTime := iterPairs_time_add q L n p
  have hActualReturn :
      prefix3 (iterPairs (rows q L n) (fullWidth q L n) p).2 =
        prefix3 (rows q L n) := by
    have h := congrArg (fun state : Nat × (Nat → Nat) => prefix3 state.2) hTime
    exact h.symm.trans hPrefix
  have hActualWidth :
      2*(iterPairs (rows q L n) (fullWidth q L n) p).1 =
        2*fullWidth q L n+p := by
    have h := congrArg Prod.fst hTime
    change fullWidth q L (n+p)=
      (iterPairs (rows q L n) (fullWidth q L n) p).1 at h
    rw [← h]
    omega
  have hL : 3≤fullWidth q L n := by
    unfold halfWidth at hWN
    omega
  exact actual_saturated_prefix_return (rows q L n) (fullWidth q L n) p
    (original_row_bounds q L ha n).1 hL hActualReturn hActualWidth

/-- The p=4 scheduler extremum has G=2 and is therefore saturated,
contradicting the original actual-prefix period-eight obstruction. -/
theorem supplied_nondepleting_period_ne_four
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) : p≠4 := by
  intro hpFour
  obtain ⟨_,hPositive,hEven,hUpper,_,_,_⟩ :=
    supplied_nondepleting_period_growth
      q L threshold ha c p hp hReturn hNonnegative n hStart
  have hSaturated : 2*profileGrowthCount c p=p := by omega
  have hEight := supplied_saturated_period_divisible_eight
    q L threshold ha c p hp hReturn hNonnegative n hStart hSaturated
  omega

/-- Any supplied literal196 nondepleting full-profile certificate has
period at least six. No actual certificate is constructed by this bound. -/
theorem decimal196_supplied_period_at_least_six
    (d q : Nat → Nat) (L threshold : Nat)
    (hCanonical : DecimalDigits.Canonical 196 d L)
    (hColumns : ∀ i, i<L → DecimalDigits.columnSum d L i=q i)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0<p)
    (hReturn : iterate profileSuccessor p c=c)
    (hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) : 6≤p := by
  have hParity := decimal196_supplied_period_even d q L threshold
    hCanonical hColumns ha c p hp hReturn hNonnegative n hStart
  have hFour := (supplied_nondepleting_period_growth
    q L threshold ha c p hp hReturn hNonnegative n hStart).2.2.2.2.2.1
  have hNotFour := supplied_nondepleting_period_ne_four
    q L threshold ha c p hp hReturn hNonnegative n hStart
  omega

#print axioms supplied_saturated_period_divisible_eight
#print axioms supplied_nondepleting_period_ne_four
#print axioms decimal196_supplied_period_at_least_six

end N152CarrySeparation.CarrySwitchOriginalSaturatedPeriodBound
