import P196.Direct196Nongrowth.ElevenFifthSamePredecessors
import P196.Direct196Nongrowth.ElevenGrandparentGrowth

/-!
SAME-four-row composition, contingent on the original ElevenGrandparentGrowth gate.
The accepted two-row history is preserved; four of its five grandparent choices
are removed using the new twenty-target rank consumer, without an age premise.
-/
namespace P196.Direct196Nongrowth.ActualElevenFifthThirdGrowth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem cases_mem_targets (r : Nat) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (p : List Nat)
    (hp : p ∈ [[9,16,2,0,r-2],[9,16,2,0,r+7],
      [9,16,11,0,r-2],[9,16,11,0,r+7],[9,16,11,9,r+7]]) :
    p ∈ ElevenGrandparentGrowth.growthTargets := by
  have hr : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  all_goals rcases hp with rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem selected_case (r : Nat) (p : List Nat)
    (hp : p ∈ [[9,16,2,0,r-2],[9,16,2,0,r+7],
      [9,16,11,0,r-2],[9,16,11,0,r+7],[9,16,11,9,r+7]])
    (hret : p ∈ ElevenGrandparentGrowth.retainedTargets) :
    p = [9,16,11,9,r+7] := by
  have hthree : p[3]! = 9 := by
    simp only [ElevenGrandparentGrowth.retainedTargets,
      List.mem_cons,List.not_mem_nil,or_false] at hret
    rcases hret with rfl | rfl | rfl | rfl <;> rfl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h | h | h | h | h
  all_goals first
    | exact h
    | have hz : p[3]! = 0 := by
        simpa using congrArg (fun w : List Nat => w[3]!) h
      omega

theorem actual196_three_incoming_growths
    (t : Nat) (f a e d : Nat → Nat) (U V W L r : Nat)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    ElevenFifthSamePredecessors.FifthHistory a e V W L r ∧
      wordPrefix (columnSum a V) 5 = [9,16,11,9,r+7] ∧
      6 ≤ U ∧ columnSum f U 0 = 18 ∧ carry (columnSum f U) U = 1 ∧
      V = U+1 ∧ L = U+3 ∧
      (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5) ∈
        ElevenGrandparentGrowth.retainedPairs := by
  have htwo := ElevenFifthSamePredecessors.actual196_history
    t a e d V W L r ha he hd hL hr0 hr1 hcurrent
  have hV : 5 ≤ V := htwo.1
  have hcases : wordPrefix (columnSum a V) 5 ∈
      [[9,16,2,0,r-2],[9,16,2,0,r+7],
       [9,16,11,0,r-2],[9,16,11,0,r+7],[9,16,11,9,r+7]] :=
    htwo.2.2.2.2.2.2.2.2.2
  have hp := cases_mem_targets r hr0 hr1 (wordPrefix (columnSum a V) 5) hcases
  have hsub : (t-2)-1 = t-3 := by omega
  have hf' : Canonical (orbit 196 ((t-2)-1)) f U := by
    simpa only [hsub] using hf
  obtain ⟨hU,hret,houter,hgrow,hVU,hpairs⟩ :=
    ElevenGrandparentGrowth.actual196_growth (t-2) f a U V hf' ha hV hp
  have hchosen := selected_case r (wordPrefix (columnSum a V) 5) hcases hret
  have hWV := htwo.2.2.1
  have hLW := htwo.2.2.2.1
  exact ⟨htwo,hchosen,hU,houter,hgrow,hVU,by omega,hpairs⟩

#print axioms actual196_three_incoming_growths
end P196.Direct196Nongrowth.ActualElevenFifthThirdGrowth
