import P196.X07AdaptiveZeros.ThirdPredecessorImageDepth

/-! The finite inverse layers form a backward-closed set in the existing
prefix relation. Its complement is therefore invariant along every actual
trajectory of width at least five. The phase16 outer coefficient8 and
the regular prefix[1,0] are both outside the set, so these seeds need no
five-step waiting premise. The inverse layers and their certified links
are reused; only the two seed exclusions require a new finite check. -/
namespace X07AdaptiveZeros.ThirdSeedExclusion
open DecimalDigits FoldedDecimal CarryHistory OverflowCarryNormalization
open SevenColumn SevenColumnProjection ThirdImageDepth
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

def inverseUnion : List (List Nat) :=
  (List.range 5).flatMap inverseLayer

/-- Reuse the existing layer certificate rather than enumerating the
inverse transducer a second time. The last layer has no predecessors. -/
theorem inverse_union_predecessor_closed (p r : List Nat)
    (hp : p∈inverseUnion) (hr : r∈prefixPredecessors p) :
    r∈inverseUnion := by
  change p∈(List.range 5).flatMap inverseLayer at hp
  obtain ⟨i,hi,hpi⟩ := List.mem_flatMap.mp hp
  have hi5 : i<5 := List.mem_range.mp hi
  have hn := image_depth_predecessor i p r hi5 hpi hr
  by_cases hnext : i+1<5
  · change r∈(List.range 5).flatMap inverseLayer
    exact List.mem_flatMap.mpr ⟨i+1,List.mem_range.mpr hnext,hn⟩
  · have hi4 : i=4 := by omega
    subst i
    exact False.elim (List.not_mem_nil hn)

private theorem finite_seed_exclusion :
    ∀ p∈inverseUnion, p.headD 0≠8 ∧ p.take 2≠[1,0] := by decide

theorem inverse_union_no_head_eight (p : List Nat) (hp : p∈inverseUnion) :
    p.headD 0≠8 := (finite_seed_exclusion p hp).1

theorem inverse_union_no_one_zero (p : List Nat) (hp : p∈inverseUnion) :
    p.take 2≠[1,0] := (finite_seed_exclusion p hp).2

theorem eighteen_predecessor_in_inverse_union (p : List Nat)
    (hp : p∈prefixPredecessors [9,9,9,9,9]) (ho : p.headD 0=18) :
    p∈inverseUnion := by
  change p∈(List.range 5).flatMap inverseLayer
  exact List.mem_flatMap.mpr
    ⟨0,by decide,image_depth_initial p hp ho⟩

/-- Backward closure gives an all-time forward exclusion. Every link is
the established actual-prefix predecessor theorem for the same orbit. -/
theorem actual_prefix_avoids_inverse_union
    (q : Nat → Nat) (L t : Nat) (ha : Admissible L q) (hL : 5≤L)
    (hseed : wordPrefix q 5∉inverseUnion) :
    wordPrefix (iterPairs q L t).2 5∉inverseUnion := by
  induction t with
  | zero => simpa only [iterPairs] using hseed
  | succ t ih =>
      intro hnext
      have hpre := actual_prefix_history_predecessor q L 5 t ha (by decide) hL
      exact ih (inverse_union_predecessor_closed _ _ hnext hpre)

theorem actual_prefix_avoids_inverse_union_of_head_eight
    (q : Nat → Nat) (L t : Nat) (ha : Admissible L q) (hL : 5≤L)
    (hseed : q 0=8) :
    wordPrefix (iterPairs q L t).2 5∉inverseUnion := by
  apply actual_prefix_avoids_inverse_union q L t ha hL
  intro hmem
  have ho := inverse_union_no_head_eight (wordPrefix q 5) hmem
  change q 0≠8 at ho
  exact ho hseed

theorem actual_prefix_avoids_inverse_union_of_one_zero
    (q : Nat → Nat) (L t : Nat) (ha : Admissible L q) (hL : 5≤L)
    (hzero : q 0=1) (hone : q 1=0) :
    wordPrefix (iterPairs q L t).2 5∉inverseUnion := by
  apply actual_prefix_avoids_inverse_union q L t ha hL
  intro hmem
  have hp := inverse_union_no_one_zero (wordPrefix q 5) hmem
  apply hp
  change [q 0,q 1]=[1,0]
  rw [hzero,hone]

/-- The established phase16 coefficient8 supplies the seed certificate
for every parameter in the current ordinary regular-family regime. -/
theorem regular_phase16_avoids_inverse_union (r t : Nat) (hr : 20≤r) :
    wordPrefix (iterPairs (regularColumns r) (phaseWord 16 r).length t).2 5∉inverseUnion := by
  have hlen := phase16_length r (by omega)
  exact actual_prefix_avoids_inverse_union_of_head_eight
    (regularColumns r) (phaseWord 16 r).length t (regular_admissible r)
    (by omega) (regular_front_values r hr).1

/-- The forbidden eighteen-outer/five-nine fragment lands in the closed
inverse set at its earlier row, with no earlier-history assumption. -/
theorem actual_eighteen_nine_prefix_mem_union
    (q : Nat → Nat) (L t : Nat) (ha : Admissible L q) (hL : 5≤L)
    (ho : (iterPairs q L t).2 0=18)
    (hn : wordPrefix (nextColumns (iterPairs q L t).2 (iterPairs q L t).1) 5=
      [9,9,9,9,9]) :
    wordPrefix (iterPairs q L t).2 5∈inverseUnion := by
  have hpre := actual_prefix_history_predecessor q L 5 t ha (by decide) hL
  change wordPrefix (iterPairs q L t).2 5∈prefixPredecessors
    (wordPrefix (nextColumns (iterPairs q L t).2 (iterPairs q L t).1) 5) at hpre
  rw [hn] at hpre
  apply eighteen_predecessor_in_inverse_union _ hpre
  change (iterPairs q L t).2 0=18
  exact ho

theorem no_eighteen_nine_prefix_of_seed_exclusion
    (q : Nat → Nat) (L t : Nat) (ha : Admissible L q) (hL : 5≤L)
    (hseed : wordPrefix q 5∉inverseUnion)
    (ho : (iterPairs q L t).2 0=18)
    (hn : wordPrefix (nextColumns (iterPairs q L t).2 (iterPairs q L t).1) 5=
      [9,9,9,9,9]) : False :=
  (actual_prefix_avoids_inverse_union q L t ha hL hseed)
    (actual_eighteen_nine_prefix_mem_union q L t ha hL ho hn)

theorem no_eighteen_nine_prefix_of_head_eight
    (q : Nat → Nat) (L t : Nat) (ha : Admissible L q) (hL : 5≤L)
    (hseed : q 0=8)
    (ho : (iterPairs q L t).2 0=18)
    (hn : wordPrefix (nextColumns (iterPairs q L t).2 (iterPairs q L t).1) 5=
      [9,9,9,9,9]) : False :=
  (actual_prefix_avoids_inverse_union_of_head_eight q L t ha hL hseed)
    (actual_eighteen_nine_prefix_mem_union q L t ha hL ho hn)

theorem no_eighteen_nine_prefix_of_one_zero
    (q : Nat → Nat) (L t : Nat) (ha : Admissible L q) (hL : 5≤L)
    (hzero : q 0=1) (hone : q 1=0)
    (ho : (iterPairs q L t).2 0=18)
    (hn : wordPrefix (nextColumns (iterPairs q L t).2 (iterPairs q L t).1) 5=
      [9,9,9,9,9]) : False :=
  (actual_prefix_avoids_inverse_union_of_one_zero q L t ha hL hzero hone)
    (actual_eighteen_nine_prefix_mem_union q L t ha hL ho hn)

#print axioms inverse_union_predecessor_closed
#print axioms inverse_union_no_head_eight
#print axioms inverse_union_no_one_zero
#print axioms eighteen_predecessor_in_inverse_union
#print axioms actual_prefix_avoids_inverse_union
#print axioms actual_prefix_avoids_inverse_union_of_head_eight
#print axioms actual_prefix_avoids_inverse_union_of_one_zero
#print axioms regular_phase16_avoids_inverse_union
#print axioms actual_eighteen_nine_prefix_mem_union
#print axioms no_eighteen_nine_prefix_of_seed_exclusion
#print axioms no_eighteen_nine_prefix_of_head_eight
#print axioms no_eighteen_nine_prefix_of_one_zero
end X07AdaptiveZeros.ThirdSeedExclusion
