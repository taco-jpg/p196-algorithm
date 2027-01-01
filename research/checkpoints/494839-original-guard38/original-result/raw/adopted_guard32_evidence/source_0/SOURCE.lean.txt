import P196.CarrySwitchOriginalPhysicalPeriodicity

/-! Exact signed lengths at the existing original physical successor.
The block expansion and normalization are imported unchanged. Equal rank
prevents a normalization group from containing two infinite fragments.
No actual infinite tail or nonnegative drift is asserted. -/
namespace N152CarrySeparation.CarrySwitchStockLineage
open PaperThreeRun
open Agent107.FoldedTransducer
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchPhysicalProfileSuccessor
open N152CarrySeparation.CarrySwitchRunControl
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchRunNormalize
open N152CarrySeparation.CarrySwitchOriginalBoundary
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate GreatestActual)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchSeedBound (transitionSupport)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Actual lengths of infinite slots in original left-to-right order. -/
def stockLengths : List MarkedRun → List Run → List Nat
  | (_,none)::ps, (_,n)::rs => n::stockLengths ps rs
  | (_,some _)::ps, _::rs => stockLengths ps rs
  | _, _ => []

/-- Signed differences between two realizations of one full marked pattern. -/
def stockDifferences : List MarkedRun → List Run → List Run → List Int
  | (_,none)::ps, (_,n)::rs, (_,m)::ss =>
      (Int.ofNat n-Int.ofNat m)::stockDifferences ps rs ss
  | (_,some _)::ps, _::rs, _::ss => stockDifferences ps rs ss
  | _, _, _ => []

theorem stock_lengths_length (K : Nat) (ps : List MarkedRun) (rs : List Run)
    (h : Fits K ps rs) : (stockLengths ps rs).length=rank ps := by
  induction ps generalizing rs with
  | nil =>
      cases rs with
      | nil => rfl
      | cons r rs => exact False.elim h
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      cases rs with
      | nil => exact False.elim h
      | cons r rs =>
          rcases r with ⟨b,n⟩
          have ht := ih rs h.2.2
          cases o <;> simp only [stockLengths,List.length_cons,rank,mark,
            if_pos rfl,ite_true,Option.some_ne_none,if_false,Nat.zero_add] <;> omega

theorem stock_differences_getD (K : Nat)
    (ps : List MarkedRun) (rs ss : List Run)
    (hR : Fits K ps rs) (hS : Fits K ps ss) (i : Nat) :
    (stockDifferences ps rs ss).getD i 0 =
      Int.ofNat ((stockLengths ps rs).getD i 0) -
        Int.ofNat ((stockLengths ps ss).getD i 0) := by
  induction ps generalizing rs ss i with
  | nil =>
      cases rs with
      | nil =>
          cases ss with
          | nil => simp only [stockDifferences,stockLengths,List.getD_nil,Int.sub_self]
          | cons s ss => exact False.elim hS
      | cons r rs => exact False.elim hR
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      cases rs with
      | nil => exact False.elim hR
      | cons r rs =>
          cases ss with
          | nil => exact False.elim hS
          | cons s ss =>
              rcases r with ⟨b,n⟩
              rcases s with ⟨c,m⟩
              cases o with
              | none =>
                  cases i with
                  | zero => rfl
                  | succ i =>
                      simpa only [stockDifferences,stockLengths,List.getD_cons_succ]
                        using ih rs ss hR.2.2 hS.2.2 i
              | some v => exact ih rs ss hR.2.2 hS.2.2 i

private theorem none_ne_some_zero : (none : Option Nat)≠some 0 := by
  intro h
  cases h

/-- Equality at this normalization step forces equality at its tail.
The only global estimate used is the existing normalize_rank_le. -/
private theorem rank_equal_step (a : Nat) (o : Option Nat) (ps : List MarkedRun)
    (h : rank (normalizeProfile ((a,o)::ps))=rank ((a,o)::ps)) :
    rank (normalizeProfile ps)=rank ps ∧
    rank (pushProfile a o (normalizeProfile ps))=mark o+rank (normalizeProfile ps) := by
  have hLe := normalize_rank_le ps
  change rank (pushProfile a o (normalizeProfile ps))=mark o+rank ps at h
  have hPush (qs : List MarkedRun) :
      rank (pushProfile a o qs) ≤ mark o+rank qs := by
    by_cases ho : o=some 0
    · rw [pushProfile.eq_def,if_pos ho]
      have hm : mark o=0 := by
        simpa only [ho] using (show mark (some 0)=0 from rfl)
      simpa only [hm,Nat.zero_add] using (Nat.le_refl (rank qs))
    · cases qs with
      | nil =>
          simpa only [pushProfile,if_neg ho,rank] using
            (Nat.le_refl (mark o+0))
      | cons p qs =>
          rcases p with ⟨b,p⟩
          by_cases hab : a=b
          · simp only [pushProfile,if_neg ho,if_pos hab,rank]
            have hm : mark (addLength o p) ≤ mark o+mark p := by
              cases o <;> cases p <;> simp only [addLength,mark,ite_true,
                Option.some_ne_none,if_false] <;> omega
            omega
          · simpa only [pushProfile,if_neg ho,if_neg hab,rank] using
              (Nat.le_refl (mark o+(mark p+rank qs)))
  have hBound := hPush (normalizeProfile ps)
  have ht : rank (normalizeProfile ps)=rank ps := by omega
  refine ⟨ht,?_⟩
  rw [ht]
  exact h

private theorem push_stock_differences
    (a : Nat) (o : Option Nat) (n m : Nat)
    (ps : List MarkedRun) (rs ss : List Run)
    (hN : coordinateMatch o 1 n) (hM : coordinateMatch o 1 m)
    (hR : Fits 1 ps rs) (hS : Fits 1 ps ss)
    (hRank : rank (pushProfile a o ps)=mark o+rank ps) :
    stockDifferences (pushProfile a o ps) (pushRun a n rs) (pushRun a m ss) =
      stockDifferences ((a,o)::ps) ((a,n)::rs) ((a,m)::ss) := by
  cases o with
  | none =>
      change 1≤n at hN
      change 1≤m at hM
      have hn : n≠0 := by omega
      have hm : m≠0 := by omega
      cases ps with
      | nil =>
          cases rs with
          | nil =>
              cases ss with
              | nil =>
                  simp only [pushProfile.eq_def,none_ne_some_zero,if_false,pushRun,
                    if_neg hn,if_neg hm,stockDifferences]
              | cons s ss => exact False.elim hS
          | cons r rs => exact False.elim hR
      | cons p ps =>
          rcases p with ⟨b,o⟩
          cases rs with
          | nil => exact False.elim hR
          | cons r rs =>
              cases ss with
              | nil => exact False.elim hS
              | cons s ss =>
                  rcases r with ⟨c,u⟩
                  rcases s with ⟨d,v⟩
                  rcases hR with ⟨hbc,hU,hR⟩
                  rcases hS with ⟨hbd,hV,hS⟩
                  subst c
                  subst d
                  by_cases hab : a=b
                  · subst b
                    cases o with
                    | none =>
                        simp only [pushProfile.eq_def,none_ne_some_zero,if_false,
                          if_pos rfl,ite_true,addLength,rank,mark,if_pos rfl,ite_true] at hRank
                        omega
                    | some w =>
                        change u=w at hU
                        change v=w at hV
                        subst u
                        subst v
                        simp only [pushProfile.eq_def,none_ne_some_zero,if_false,
                          if_pos rfl,ite_true,pushRun,if_neg hn,if_neg hm,addLength,
                          stockDifferences]
                        apply congrArg (fun z : Int => z::stockDifferences ps rs ss)
                        change (((n+w : Nat) : Int)-((m+w : Nat) : Int)) =
                          (n : Int)-(m : Int)
                        rw [Int.natCast_add,Int.natCast_add]
                        omega
                  · simp only [pushProfile.eq_def,none_ne_some_zero,if_false,
                      if_neg hab,pushRun,if_neg hn,if_neg hm,stockDifferences]
  | some w =>
      change n=w at hN
      change m=w at hM
      subst n
      subst m
      by_cases hw : w=0
      · subst w
        simp only [pushProfile.eq_def,if_pos rfl,ite_true,pushRun,stockDifferences]
      · have ho : (some w : Option Nat)≠some 0 :=
          fun he => hw (Option.some.inj he)
        cases ps with
        | nil =>
            cases rs with
            | nil =>
                cases ss with
                | nil =>
                    simp only [pushProfile.eq_def,if_neg ho,pushRun,if_neg hw,
                      stockDifferences]
                | cons s ss => exact False.elim hS
            | cons r rs => exact False.elim hR
        | cons p ps =>
            rcases p with ⟨b,o⟩
            cases rs with
            | nil => exact False.elim hR
            | cons r rs =>
                cases ss with
                | nil => exact False.elim hS
                | cons s ss =>
                    rcases r with ⟨c,u⟩
                    rcases s with ⟨d,v⟩
                    rcases hR with ⟨hbc,hU,hR⟩
                    rcases hS with ⟨hbd,hV,hS⟩
                    subst c
                    subst d
                    by_cases hab : a=b
                    · subst b
                      cases o with
                      | none =>
                          simp only [pushProfile.eq_def,if_neg ho,if_pos rfl,ite_true,pushRun,
                            if_neg hw,addLength,stockDifferences]
                          apply congrArg (fun z : Int => z::stockDifferences ps rs ss)
                          change (((w+u : Nat) : Int)-((w+v : Nat) : Int)) =
                            (u : Int)-(v : Int)
                          rw [Int.natCast_add,Int.natCast_add]
                          omega
                      | some z =>
                          simp only [pushProfile.eq_def,if_neg ho,if_pos rfl,ite_true,pushRun,
                            if_neg hw,addLength,stockDifferences]
                    · simp only [pushProfile.eq_def,if_neg ho,if_neg hab,pushRun,
                        if_neg hw,stockDifferences]

/-- Equal infinite rank makes normalization preserve every ordered signed
stock difference. Exact finite lengths and positive infinite reserve remain
explicit; no arbitrary matching or permutation of stock identities is used. -/
theorem normalize_stock_differences
    (ps : List MarkedRun) (rs ss : List Run)
    (hR : Fits 1 ps rs) (hS : Fits 1 ps ss)
    (hRank : rank (normalizeProfile ps)=rank ps) :
    stockDifferences (normalizeProfile ps) (normalizeRuns rs) (normalizeRuns ss) =
      stockDifferences ps rs ss := by
  induction ps generalizing rs ss with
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
          cases ss with
          | nil => exact False.elim hS
          | cons s ss =>
              rcases r with ⟨b,n⟩
              rcases s with ⟨c,m⟩
              rcases hR with ⟨hab,hN,hR⟩
              rcases hS with ⟨hac,hM,hS⟩
              subst b
              subst c
              obtain ⟨hTail,hPush⟩ := rank_equal_step a o ps hRank
              change stockDifferences (pushProfile a o (normalizeProfile ps))
                (pushRun a n (normalizeRuns rs)) (pushRun a m (normalizeRuns ss)) =
                stockDifferences ((a,o)::ps) ((a,n)::rs) ((a,m)::ss)
              rw [push_stock_differences a o n m (normalizeProfile ps)
                (normalizeRuns rs) (normalizeRuns ss) hN hM
                (normalize_fits 1 (by omega) ps rs hR)
                (normalize_fits 1 (by omega) ps ss hS) hPush]
              have ht := ih rs ss hR hS hTail
              cases o <;> simp only [stockDifferences,ht]

private theorem finite_prefix_differences (fs : List Run)
    (ps : List MarkedRun) (rs ss : List Run) :
    stockDifferences (finiteFragments fs++ps) (fs++rs) (fs++ss) =
      stockDifferences ps rs ss := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      rcases f with ⟨a,n⟩
      simpa only [finiteFragments,List.map_cons,List.cons_append,stockDifferences]
        using ih

private theorem block_prefix_differences
    (a : Nat) (o : Option Nat) (n m l b delay growth : Nat)
    (ps : List MarkedRun) (rs ss : List Run)
    (hN : coordinateMatch o 3 n) (hM : coordinateMatch o 3 m) :
    stockDifferences (profileBlock a o l b delay growth++ps)
      (blockFragments a n l b delay growth++rs)
      (blockFragments a m l b delay growth++ss) =
      stockDifferences ((a,o)::ps) ((a,n)::rs) ((a,m)::ss) := by
  cases o with
  | some v =>
      change n=v at hN
      change m=v at hM
      subst n
      subst m
      exact finite_prefix_differences (blockFragments a v l b delay growth) ps rs ss
  | none =>
      change 3≤n at hN
      change 3≤m at hM
      have hn0 : n≠0 := by omega
      have hm0 : m≠0 := by omega
      have hn1 : n≠1 := by omega
      have hm1 : m≠1 := by omega
      by_cases hg : growth=0
      · simp only [profileBlock,blockFragments,if_pos hg,if_neg hn0,if_neg hm0,
          if_neg hn1,if_neg hm1,List.cons_append,List.nil_append,stockDifferences]
        apply congrArg (fun z : Int => z::stockDifferences ps rs ss)
        change (((n-2 : Nat) : Int)-((m-2 : Nat) : Int)) =
          (n : Int)-(m : Int)
        rw [Int.ofNat_sub (show 2≤n from by omega),
          Int.ofNat_sub (show 2≤m from by omega)]
        omega
      · simp only [profileBlock,blockFragments,if_neg hg,if_neg hn0,if_neg hm0,
          List.cons_append,List.nil_append,stockDifferences]
        apply congrArg (fun z : Int => z::stockDifferences ps rs ss)
        change (((n-1 : Nat) : Int)-((m-1 : Nat) : Int)) =
          (n : Int)-(m : Int)
        rw [Int.ofNat_sub (show 1≤n from by omega),
          Int.ofNat_sub (show 1≤m from by omega)]
        omega

private theorem run_prefix_differences
    (ps : List MarkedRun) (rs ss : List Run) (l h delay growth : Nat)
    (qs : List MarkedRun) (us vs : List Run)
    (hR : Fits 3 ps rs) (hS : Fits 3 ps ss) :
    stockDifferences (profileFragments ps l h delay growth++qs)
      (runFragments rs l h delay growth++us)
      (runFragments ss l h delay growth++vs) =
      stockDifferences ps rs ss++stockDifferences qs us vs := by
  induction ps generalizing rs ss l delay with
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
          cases ss with
          | nil => exact False.elim hS
          | cons s ss =>
              rcases r with ⟨b,n⟩
              rcases s with ⟨c,m⟩
              rcases hR with ⟨hab,hN,hR⟩
              rcases hS with ⟨hac,hM,hS⟩
              subst b
              subst c
              have hLR := fits_labels 3 ps rs hR
              have hLS := fits_labels 3 ps ss hS
              simp only [profileFragments,runFragments,← hLR,← hLS,List.append_assoc]
              rw [block_prefix_differences a o n m l
                (labelExit (ps.map Prod.fst).reverse h) delay growth _ _ _ hN hM]
              have ht := ih rs ss (blockCarry a l)
                ((a+labelExit (ps.map Prod.fst).reverse h)%10) hR hS
              cases o <;> simp only [stockDifferences,List.cons_append,ht]

/-- The imported literal block formulas subtract two cells in the flat case
and one in the growing case. Under reserve three, these exact shortenings
preserve differences; all finite and true-terminal fragments are identical. -/
theorem complete_fragment_stock_differences
    (ps : List MarkedRun) (rs ss : List Run) (center : Option Nat)
    (hR : Fits 3 ps rs) (hS : Fits 3 ps ss) :
    stockDifferences (completeProfileFragments ps center)
      (completeFragments rs center) (completeFragments ss center) =
      stockDifferences ps rs ss := by
  have hLR := fits_labels 3 ps rs hR
  have hLS := fits_labels 3 ps ss hS
  let labels := ps.map Prod.fst
  let g := finalCarry labels center
  let h := centerInlet labels center
  let tf := terminalFragments (terminalExtra (terminalState labels center) center)
  have hz : stockDifferences (finiteFragments tf) tf tf=[] := by
    simpa only [List.append_nil,stockDifferences] using
      finite_prefix_differences tf [] [] []
  have hd := run_prefix_differences ps rs ss 0 h g g
    (finiteFragments tf) tf tf hR hS
  simp only [hz,List.append_nil] at hd
  simpa only [completeProfileFragments,completeFragments,← hLR,← hLS,
    labels,g,h,tf] using hd

/-- Full physical fragments plus rank equality give exact signed stock
differences after every zero deletion and equal-label merge. -/
theorem successor_stock_differences
    (ps : List MarkedRun) (rs ss : List Run) (center : Option Nat)
    (hR : Fits 3 ps rs) (hS : Fits 3 ps ss)
    (hRank : rank (successor ps center)=rank ps) :
    stockDifferences (successor ps center)
      (normalizeRuns (completeFragments rs center))
      (normalizeRuns (completeFragments ss center)) =
      stockDifferences ps rs ss := by
  have hNorm : rank (normalizeProfile (completeProfileFragments ps center)) =
      rank (completeProfileFragments ps center) := by
    rw [complete_profile_rank]
    exact hRank
  exact (normalize_stock_differences
    (completeProfileFragments ps center)
    (completeFragments rs center) (completeFragments ss center)
    (complete_profile_fit 1 (by omega) ps rs center hR)
    (complete_profile_fit 1 (by omega) ps ss center hS) hNorm).trans
      (complete_fragment_stock_differences ps rs ss center hR hS)

/-- A fixed literal reference realization; infinite inputs have length three.
It is an algebraic reference, not an asserted actual orbit row. -/
def referenceRuns (ps : List MarkedRun) : List Run :=
  ps.map (fun p => (p.1,p.2.getD 3))

theorem reference_runs_fit (ps : List MarkedRun) : Fits 3 ps (referenceRuns ps) := by
  induction ps with
  | nil => exact True.intro
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      refine ⟨rfl,?_,ih⟩
      cases o with
      | none => exact Nat.le_refl 3
      | some v => rfl

/-- The exact signed offset is computed from fixed controls, fixed finite
lengths and the true center. Stock order is inherited from the literal list. -/
def signedStockShift (ps : List MarkedRun) (center : Option Nat) (i : Nat) : Int :=
  Int.ofNat ((stockLengths (successor ps center)
    (normalizeRuns (completeFragments (referenceRuns ps) center))).getD i 0) -
  Int.ofNat ((stockLengths ps (referenceRuns ps)).getD i 0)

theorem successor_stock_affine
    (ps : List MarkedRun) (rs : List Run) (center : Option Nat)
    (hR : Fits 3 ps rs) (hRank : rank (successor ps center)=rank ps) (i : Nat) :
    Int.ofNat ((stockLengths (successor ps center)
      (normalizeRuns (completeFragments rs center))).getD i 0) =
      Int.ofNat ((stockLengths ps rs).getD i 0)+signedStockShift ps center i := by
  have hRef := reference_runs_fit ps
  have hd := successor_stock_differences ps rs (referenceRuns ps) center hR hRef hRank
  have hAt := congrArg (fun xs : List Int => xs.getD i 0) hd
  dsimp only at hAt
  have hOR := normalize_fits 1 (by omega)
    (completeProfileFragments ps center) (completeFragments rs center)
    (complete_profile_fit 1 (by omega) ps rs center hR)
  have hOS := normalize_fits 1 (by omega)
    (completeProfileFragments ps center) (completeFragments (referenceRuns ps) center)
    (complete_profile_fit 1 (by omega) ps (referenceRuns ps) center hRef)
  rw [stock_differences_getD 1 (successor ps center)
    (normalizeRuns (completeFragments rs center))
    (normalizeRuns (completeFragments (referenceRuns ps) center)) hOR hOS i,
    stock_differences_getD 3 ps rs (referenceRuns ps) hR hRef i] at hAt
  dsimp only [signedStockShift]
  omega

/-- Identify the actual reduced successor with the existing complete literal
fragment normalization. This is only the exact-list attachment of the
imported original_complete_control_expansion. -/
theorem actual_runs_normalized_successor
    (q : Nat → Nat) (L : Nat) (ha : FoldedDecimal.Admissible L q) (n : Nat) :
    actualRuns q L (n+1) =
      normalizeRuns (completeFragments (actualRuns q L n)
        (inputCenter (fullWidth q L n) (rows q L n))) := by
  let c := inputCenter (fullWidth q L n) (rows q L n)
  have hr := reducedRuns_spec (halfWord (rows q L n) (fullWidth q L n))
  have hPhysical := original_complete_control_expansion
    (rows q L n) (fullWidth q L n) (original_row_bounds q L ha n).1
    (actualRuns q L n) (reduced_positive _ hr.1) hr.2
  have hPairs := congrArg Agent107.FoldedTransducer.Word.pairs hPhysical
  change halfWord (rows q L (n+1)) (fullWidth q L (n+1)) =
    (completeOutput (actualRuns q L n) c).pairs at hPairs
  have hn := normalize_runs_spec (completeFragments (actualRuns q L n) c)
  apply reducedRuns_eq
  · exact hn.1
  · exact hn.2.trans ((complete_fragments_expand (actualRuns q L n) c).trans hPairs.symm)

/-- Exact affine stock lengths on one original n/n+1 edge, together with
the full target marked pattern and true center. No edited source is
asserted to lie on the original history. -/
theorem actual_stock_step_affine
    (q : Nat → Nat) (L : Nat) (ha : FoldedDecimal.Admissible L q)
    (n : Nat) (ps : List MarkedRun) (center : Option Nat)
    (hFit : Fits 3 ps (actualRuns q L n))
    (hCenter : inputCenter (fullWidth q L n) (rows q L n)=center)
    (hRank : rank (successor ps center)=rank ps) :
    centerWord (rows q L (n+1)) (fullWidth q L (n+1)) =
        (successorCenter ps center).toList ∧
    Fits 1 (successor ps center) (actualRuns q L (n+1)) ∧
    ∀ i : Nat,
      Int.ofNat ((stockLengths (successor ps center)
        (actualRuns q L (n+1))).getD i 0) =
      Int.ofNat ((stockLengths ps (actualRuns q L n)).getD i 0) +
        signedStockShift ps center i := by
  have hr := reducedRuns_spec (halfWord (rows q L n) (fullWidth q L n))
  obtain ⟨os,hReduced,hExpand,hOut,hC,hBound,hUnique⟩ :=
    original_profile_successor (rows q L n) (fullWidth q L n)
      (original_row_bounds q L ha n).1 ps (actualRuns q L n) 1
      (by omega) hr.1 hr.2 hFit
  have hActual : actualRuns q L (n+1)=os :=
    reducedRuns_eq _ os hReduced hExpand
  rw [hCenter] at hOut hC
  refine ⟨hC,?_,?_⟩
  · simpa only [hActual] using hOut
  · intro i
    have hNext := actual_runs_normalized_successor q L ha n
    rw [hCenter] at hNext
    simpa only [← hNext] using
      successor_stock_affine ps (actualRuns q L n) center hFit hRank i

/-- This small list/vector bridge follows the existing b480 marked_fits
argument, using its public getD and Fits endpoints; no physical theorem is
reproved. -/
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

private theorem realizes_center (q : Nat → Nat) (L threshold : Nat)
    (c : Candidate) (K n : Nat) (h : Realizes q L threshold c K n) :
    inputCenter (fullWidth q L n) (rows q L n)=c.1.2.head? := by
  have hc := h.1.2.2
  change centerWord (rows q L n) (fullWidth q L n)=c.1.2 at hc
  have ht : (inputCenter (fullWidth q L n) (rows q L n)).toList=c.1.2 := by
    unfold inputCenter
    unfold centerWord at hc
    by_cases he : fullWidth q L n%2=0
    · simpa only [if_pos he,Option.toList] using hc
    · simpa only [if_neg he,Option.toList] using hc
  have hh := congrArg List.head? ht
  cases he : inputCenter (fullWidth q L n) (rows q L n) with
  | none => simpa only [he,Option.toList,List.head?_nil] using hh
  | some a => simpa only [he,Option.toList,List.head?_cons] using hh

private theorem greatest_successor
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c) :
    GreatestActual q L threshold (profileSuccessor c) := by
  obtain ⟨N,points,hN,hInjective,hRange,hPositive,hOutgoing,hRestricted,hEdges,hPeriods⟩ :=
    N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity.original_periodic_profile_family
      q L B threshold ha hLow
  obtain ⟨i,hi⟩ := (hRange c).mpr hc
  obtain ⟨j,hj⟩ := hOutgoing i
  apply (hRange (profileSuccessor c)).mp
  exact ⟨j,hj.symm.trans (congrArg profileSuccessor hi)⟩

/-- At a greatest actual profile, rank equality follows from the existing
finite-family closure and the two global maximum inequalities. Thus the
actual affine edge needs no extra nonmerge or rank-retention assumption. -/
theorem greatest_actual_stock_step
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c) (n : Nat)
    (hReal : Realizes q L threshold c 3 n) :
    centerWord (rows q L (n+1)) (fullWidth q L (n+1)) =
        (profileSuccessor c).1.2 ∧
    Fits 1 (markedPattern (profileSuccessor c).1.1 (profileSuccessor c).2)
      (actualRuns q L (n+1)) ∧
    ∀ i : Nat,
      Int.ofNat ((stockLengths
        (markedPattern (profileSuccessor c).1.1 (profileSuccessor c).2)
        (actualRuns q L (n+1))).getD i 0) =
      Int.ofNat ((stockLengths (markedPattern c.1.1 c.2)
        (actualRuns q L n)).getD i 0) +
      signedStockShift (markedPattern c.1.1 c.2) c.1.2.head? i := by
  have hf := greatest_successor q L B threshold ha hLow c hc
  have hRanks :
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank (profileSuccessor c) =
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank c :=
    Nat.le_antisymm (hc.2 _ hf.1) (hf.2 _ hc.1)
  have hs : rank (markedPattern c.1.1 c.2) =
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank c := by
    simpa only [markedPattern,
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank] using
      rank_ofFn c.1.1.length (fun i => (c.1.1[i],c.2 i))
  have ht : rank (targetMarked c.1.1 c.1.2 c.2) =
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank (profileSuccessor c) := by
    change rank (targetMarked c.1.1 c.1.2 c.2)=
      N152CarrySeparation.CarrySwitchGlobalRank.infiniteRank
        ((targetMarked c.1.1 c.1.2 c.2).map Prod.fst).length
        (fun i => ((targetMarked c.1.1 c.1.2 c.2).getD i.val (0,none)).2)
    have hAt (n : Nat) (hn : n=(targetMarked c.1.1 c.1.2 c.2).length) :
        rank (targetMarked c.1.1 c.1.2 c.2)=
          N152CarrySeparation.CarrySwitchGlobalRank.infiniteRank n
            (fun i : Fin n =>
              ((targetMarked c.1.1 c.1.2 c.2).getD i.val (0,none)).2) := by
      subst n
      exact rank_eq_getD (targetMarked c.1.1 c.1.2 c.2)
    exact hAt _ (by simp only [List.length_map])
  have hRank : rank (successor (markedPattern c.1.1 c.2) c.1.2.head?) =
      rank (markedPattern c.1.1 c.2) :=
    ht.trans (hRanks.trans hs.symm)
  have hJoint := (original_realized_profile_successor q L threshold ha
    c.1.1 c.1.2 c.2 hc.1).1
  have hMarks :
      markedPattern (profileSuccessor c).1.1 (profileSuccessor c).2 =
        successor (markedPattern c.1.1 c.2) c.1.2.head? :=
    (joint_actual_target_is_successor q L threshold ha c.1.1 c.1.2
      (targetPattern c.1.1 c.1.2 c.2) (targetCenter c.1.1 c.1.2 c.2)
      c.2 (targetProfile c.1.1 c.1.2 c.2) hJoint).1
  have hStep := actual_stock_step_affine q L ha n
    (markedPattern c.1.1 c.2) c.1.2.head?
    (realizes_fits q L threshold c 3 n hReal)
    (realizes_center q L threshold c 3 n hReal) hRank
  rw [← hMarks] at hStep
  exact hStep

private theorem greatest_iterate
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c) (j : Nat) :
    GreatestActual q L threshold (iterate profileSuccessor j c) := by
  induction j with
  | zero => exact hc
  | succ j ih =>
      exact greatest_successor q L B threshold ha hLow
        (iterate profileSuccessor j c) ih

/-- Every chosen finite common window has exact signed per-stock edge
updates, with all its original row/width identities retained. The start
can depend on duration and reserve; no one infinite actual tail is chosen. -/
theorem original_common_window_signed_steps
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c)
    (t T H : Nat) :
    ∃ n, T≤n ∧
      (∀ j, j≤t →
        FoldedDecimal.Admissible (fullWidth q L (n+j)) (rows q L (n+j)) ∧
        Reduced (actualRuns q L (n+j)) ∧
        expand (actualRuns q L (n+j))=
          halfWord (rows q L (n+j)) (fullWidth q L (n+j)) ∧
        Realizes q L threshold (iterate profileSuccessor j c) H (n+j)) ∧
      (∀ j, j<t →
        rows q L (n+(j+1))=
          FoldedDecimal.nextColumns (rows q L (n+j)) (fullWidth q L (n+j)) ∧
        fullWidth q L (n+(j+1))=
          FoldedDecimal.nextWidth (rows q L (n+j)) (fullWidth q L (n+j))) ∧
      (∀ j, j<t → ∀ i : Nat,
        Int.ofNat ((stockLengths
          (markedPattern (iterate profileSuccessor (j+1) c).1.1
            (iterate profileSuccessor (j+1) c).2)
          (actualRuns q L (n+(j+1)))).getD i 0) =
        Int.ofNat ((stockLengths
          (markedPattern (iterate profileSuccessor j c).1.1
            (iterate profileSuccessor j c).2)
          (actualRuns q L (n+j))).getD i 0) +
        signedStockShift
          (markedPattern (iterate profileSuccessor j c).1.1
            (iterate profileSuccessor j c).2)
          (iterate profileSuccessor j c).1.2.head? i) := by
  obtain ⟨n,hn,hRows,hSteps⟩ :=
    N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity.original_common_window_witness
      q L B threshold ha hLow c hc t T (max H 3)
  have hH : H≤max H 3 := Nat.le_max_left H 3
  have hThree : 3≤max H 3 := Nat.le_max_right H 3
  refine ⟨n,hn,?_,hSteps,?_⟩
  · intro j hj
    have hr := hRows j hj
    exact ⟨hr.1,hr.2.1,hr.2.2.1,
      N152CarrySeparation.CarrySwitchOriginalCommonWindow.realizes_downward
        q L threshold (iterate profileSuccessor j c) H (max H 3) (n+j)
        hH hr.2.2.2⟩
  · intro j hj i
    have hr := hRows j (by omega)
    have hReal :=
      N152CarrySeparation.CarrySwitchOriginalCommonWindow.realizes_downward
        q L threshold (iterate profileSuccessor j c) 3 (max H 3) (n+j)
        hThree hr.2.2.2
    have hStep := greatest_actual_stock_step q L B threshold ha hLow
      (iterate profileSuccessor j c)
      (greatest_iterate q L B threshold ha hLow c hc j) (n+j) hReal
    simpa only [iterate,Nat.add_assoc] using hStep.2.2 i

#print axioms stock_lengths_length
#print axioms stock_differences_getD
#print axioms normalize_stock_differences
#print axioms complete_fragment_stock_differences
#print axioms successor_stock_differences
#print axioms reference_runs_fit
#print axioms successor_stock_affine
#print axioms actual_runs_normalized_successor
#print axioms actual_stock_step_affine
#print axioms greatest_actual_stock_step
#print axioms original_common_window_signed_steps

end N152CarrySeparation.CarrySwitchStockLineage
