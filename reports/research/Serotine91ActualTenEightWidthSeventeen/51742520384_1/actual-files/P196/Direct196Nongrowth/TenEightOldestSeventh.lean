import P196.Direct196Nongrowth.FixedIncomingSevenTerminal

namespace P196.Direct196Nongrowth.TenEightOldestSeventh
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
open FixedIncomingSevenLiftCuts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def historyCases : List (List (List Nat) × List Nat) :=
  [([[10,2,8,5,5,8],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[1,10]),
   ([[10,2,8,5,5,17],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[1,10]),
   ([[10,11,8,5,5,8],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[1,10]),
   ([[10,11,8,5,5,17],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[1,10]),
   ([[10,11,8,5,14,8],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[1,10]),
   ([[10,11,8,5,14,17],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[1,10]),
   ([[10,2,8,14,15,9],[1,3,10,13,11,5],[2,7,1,8,3,12],[4,14,2,16,7,4],[9,8,6,12,15,9],[18,16,13,5,11,9],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[3]),
   ([[10,11,8,5,15,9],[1,3,10,13,11,5],[2,7,1,8,3,12],[4,14,2,16,7,4],[9,8,6,12,15,9],[18,16,13,5,11,9],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[3])]

def checkCase (row : List (List Nat) × List Nat) : Bool :=
  (List.range 19).all (fun a =>
    (walk [row.1[0]! ++ [a]] row.1.tail).all (fun w =>
      decide (w[6]! = 3 → a ∈ row.2)))

private theorem checked_case_0 : checkCase ([[10,2,8,5,5,8],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[1,10]) = true := by
  decide

private theorem checked_case_1 : checkCase ([[10,2,8,5,5,17],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[1,10]) = true := by
  decide

private theorem checked_case_2 : checkCase ([[10,11,8,5,5,8],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[1,10]) = true := by
  decide

private theorem checked_case_3 : checkCase ([[10,11,8,5,5,17],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[1,10]) = true := by
  decide

private theorem checked_case_4 : checkCase ([[10,11,8,5,14,8],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[1,10]) = true := by
  decide

private theorem checked_case_5 : checkCase ([[10,11,8,5,14,17],[1,3,10,13,10,13],[2,7,1,8,2,7],[4,14,2,16,4,14],[9,8,6,12,10,9],[18,16,13,5,2,0],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[1,10]) = true := by
  decide

private theorem checked_case_6 : checkCase ([[10,2,8,14,15,9],[1,3,10,13,11,5],[2,7,1,8,3,12],[4,14,2,16,7,4],[9,8,6,12,15,9],[18,16,13,5,11,9],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[3]) = true := by
  decide

private theorem checked_case_7 : checkCase ([[10,11,8,5,15,9],[1,3,10,13,11,5],[2,7,1,8,3,12],[4,14,2,16,7,4],[9,8,6,12,15,9],[18,16,13,5,11,9],[9,16,11,9,7,2],[10,6,9,1,17,9],[1,7,15,10,9,8]],[3]) = true := by
  decide

theorem checked_history_cases : historyCases.all checkCase = true := by
  simp only [historyCases,List.all_cons,List.all_nil,checked_case_0,checked_case_1,checked_case_2,checked_case_3,checked_case_4,checked_case_5,checked_case_6,checked_case_7,Bool.true_and]

private theorem case_length (ps : List (List Nat)) (allowed : List Nat)
    (hcase : (ps,allowed) ∈ historyCases) : ps.length = 9 := by
  have hchecked : historyCases.all (fun row => decide (row.1.length = 9)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hchecked) (ps,allowed) hcase)

/-- Apply the accepted walk to these SAME nine canonical rows. -/
theorem numeric_oldest_seventh
    (n t : Nat) (ps : List (List Nat)) (allowed : List Nat)
    (hcase : (ps,allowed) ∈ historyCases)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i < ps.length →
      Canonical (orbit n (t+i)) (d i) (W i))
    (hw : ∀ i : Nat, i < ps.length → 7 ≤ W i)
    (hp : ∀ i : Nat, i < ps.length →
      wordPrefix (columnSum (d i) (W i)) 6 = ps[i]!)
    (hthree : columnSum (d (ps.length-1)) (W (ps.length-1)) 6 = 3) :
    columnSum (d 0) (W 0) 6 ∈ allowed := by
  have hlength := case_length ps allowed hcase
  cases ps with
  | nil =>
      simp only [List.length_nil] at hlength
      omega
  | cons p ps =>
      have hc0 := hc 0 (by simp)
      have hw0 := hw 0 (by simp)
      have ha := NormalizationBridge.canonical_admissible
        (orbit n (t+0)) (d 0) (W 0) hc0
      have hbound := ha.2.2.1 6 (by omega)
      have hfirst : wordPrefix (columnSum (d 0) (W 0)) 6 = p := by
        simpa using hp 0 (by simp)
      have hs : wordPrefix (columnSum (d 0) (W 0)) 7 ∈
          [p ++ [columnSum (d 0) (W 0) 6]] := by
        apply List.mem_singleton.mpr
        change wordPrefix (columnSum (d 0) (W 0)) 6 ++
          [columnSum (d 0) (W 0) 6] = _
        rw [hfirst]
      have hcs : ∀ i : Nat, i ≤ ps.length →
          Canonical (orbit n (t+i)) (d i) (W i) := by
        intro i hi
        exact hc i (by simp only [List.length_cons]; omega)
      have hws : ∀ i : Nat, i ≤ ps.length → 7 ≤ W i := by
        intro i hi
        exact hw i (by simp only [List.length_cons]; omega)
      have hps : ∀ i : Nat, i < ps.length →
          wordPrefix (columnSum (d (i+1)) (W (i+1))) 6 = ps[i]! := by
        intro i hi
        simpa using hp (i+1) (by simp only [List.length_cons]; omega)
      have hfinal := FixedIncomingSevenTerminal.walk_contains_numeric
        ps [p ++ [columnSum (d 0) (W 0) 6]] n t d W hcs hws hps hs
      have hrow := (List.all_eq_true.mp checked_history_cases) (p::ps,allowed) hcase
      change (List.range 19).all (fun a =>
        (walk [p ++ [a]] ps).all (fun w =>
          decide (w[6]! = 3 → a ∈ allowed))) = true at hrow
      have hforStart := (List.all_eq_true.mp hrow) (columnSum (d 0) (W 0) 6)
        (List.mem_range.mpr (by omega))
      have hfinalImp := of_decide_eq_true ((List.all_eq_true.mp hforStart)
        (wordPrefix (columnSum (d ps.length) (W ps.length)) 7) hfinal)
      change columnSum (d ps.length) (W ps.length) 6 = 3 at hthree
      exact hfinalImp hthree

private theorem initial_width_thirteen
    (d : Nat → Nat) (W : Nat) (hW : 10 ≤ W)
    (ps : List (List Nat)) (allowed : List Nat)
    (hcase : (ps,allowed) ∈ historyCases)
    (hp : wordPrefix (columnSum d W) 6 = ps[0]!)
    (hv : columnSum d W 6 ∈ allowed) : 13 ≤ W := by
  have hchecked : historyCases.all (fun row =>
      decide (row.1[0]![4]! ≠ row.1[0]![5]! ∧
        row.1[0]![4]! ∉ row.2 ∧ row.1[0]![5]! ∉ row.2)) = true := by
    decide
  have hshape := of_decide_eq_true
    ((List.all_eq_true.mp hchecked) (ps,allowed) hcase)
  have h4 : columnSum d W 4 = ps[0]![4]! := by
    exact congrArg (fun xs : List Nat => xs[4]!) hp
  have h5 : columnSum d W 5 = ps[0]![5]! := by
    exact congrArg (fun xs : List Nat => xs[5]!) hp
  have hn45 : columnSum d W 4 ≠ columnSum d W 5 := by
    rw [h4,h5]
    exact hshape.1
  have hn4 : columnSum d W 4 ∉ allowed := by
    rw [h4]
    exact hshape.2.1
  have hn5 : columnSum d W 5 ∉ allowed := by
    rw [h5]
    exact hshape.2.2
  by_cases hlarge : 13 ≤ W
  · exact hlarge
  · have hsmall : W = 10 ∨ W = 11 ∨ W = 12 := by omega
    rcases hsmall with rfl | rfl | rfl
    · change d 4 + d 5 ≠ d 5 + d 4 at hn45
      omega
    · have hs := columnSum_symmetric d 11 6 (by decide)
      change columnSum d 11 6 = columnSum d 11 4 at hs
      rw [hs] at hv
      exact False.elim (hn4 hv)
    · have hs := columnSum_symmetric d 12 6 (by decide)
      change columnSum d 12 6 = columnSum d 12 5 at hs
      rw [hs] at hv
      exact False.elim (hn5 hv)

theorem numeric_oldest_width
    (n t : Nat) (ps : List (List Nat)) (allowed : List Nat)
    (hcase : (ps,allowed) ∈ historyCases)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i < ps.length →
      Canonical (orbit n (t+i)) (d i) (W i))
    (hw : ∀ i : Nat, i < ps.length → 7 ≤ W i)
    (hp : ∀ i : Nat, i < ps.length →
      wordPrefix (columnSum (d i) (W i)) 6 = ps[i]!)
    (hthree : columnSum (d (ps.length-1)) (W (ps.length-1)) 6 = 3)
    (hW0 : 10 ≤ W 0) :
    13 ≤ W 0 ∧ columnSum (d 0) (W 0) 6 ∈ allowed := by
  have hv := numeric_oldest_seventh n t ps allowed hcase d W hc hw hp hthree
  have hlen := case_length ps allowed hcase
  have hp0 := hp 0 (by omega)
  exact ⟨initial_width_thirteen (d 0) (W 0) hW0 ps allowed hcase hp0 hv,hv⟩

#print axioms checked_history_cases
#print axioms numeric_oldest_seventh
#print axioms numeric_oldest_width
end P196.Direct196Nongrowth.TenEightOldestSeventh
