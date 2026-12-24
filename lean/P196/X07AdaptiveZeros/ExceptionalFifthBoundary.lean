import P196.X07AdaptiveZeros.OuterTwoActual

/-! Exact initial carry ports for the exceptional fifth-predecessor
product. The first overflowing source is followed by prefixes[1,6],
[2,12] and[5,4]. Every port below is a carry of its complete actual word.
The existing executable two-column inverse and actual prefix projection
are reused. No product-state enumeration or centre argument occurs here. -/
namespace X07AdaptiveZeros.ExceptionalFifthBoundary
open DecimalDigits FoldedDecimal SevenColumnProjection

theorem prefix_predecessors_one_six :
    SevenColumn.prefixPredecessors [1,6]=[[10,5],[10,14]] := by decide

/-- The source of the exceptional[1,6] prefix overflows and has exterior
coefficient10. Its farther high carry remains an actual binary port; it
is not asserted to be zero. -/
theorem actual_fifth_boundary (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2≤L)
    (hzero : nextColumns q L 0=1) (hone : nextColumns q L 1=6) :
    q 0=10 ∧ (q 1=5 ∨ q 1=14) ∧ carry q L=1 ∧
      carry q 2=(q 1+1)/10 := by
  have hp := actual_mem_prefixPredecessors q L 2 ha (by decide) hL
  change [q 0,q 1]∈SevenColumn.prefixPredecessors
    [nextColumns q L 0,nextColumns q L 1] at hp
  rw [hzero,hone,prefix_predecessors_one_six] at hp
  have hc : (q 0=10 ∧ q 1=5) ∨ (q 0=10 ∧ q 1=14) := by simpa using hp
  have hprefix : q 0=10 ∧ (q 1=5 ∨ q 1=14) := by
    rcases hc with h | h
    · exact ⟨h.1,Or.inl h.2⟩
    · exact ⟨h.1,Or.inr h.2⟩
  have hmap := outer_two_actual_transition q L ha hL
  have he := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hq1 := ha.2.2.1 1 (by omega)
  have hg : carry q L=1 := by
    have h := hmap.2
    unfold outerTwoCarry at h
    rw [hprefix.1] at h
    omega
  have hlo : carry q 2=(q 1+1)/10 := by
    change (q 1+(q 0+0)/10)/10=(q 1+1)/10
    rw [hprefix.1]
  exact ⟨hprefix.1,hprefix.2,hg,hlo⟩

/-- The fourth-predecessor row starts with zero low and high carries at
column2. Nongrowth is a consequence of the actual source prefix. -/
theorem actual_one_six_to_two_twelve_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2≤L)
    (hzero : q 0=1) (hone : q 1=6)
    (hnextZero : nextColumns q L 0=2) (hnextOne : nextColumns q L 1=12) :
    carry q 2=0 ∧ carry q (L-2)=0 ∧ carry q L=0 := by
  obtain ⟨hmap,hcarry⟩ := outer_two_actual_transition q L ha hL
  rw [hzero,hone,hnextZero,hnextOne] at hmap
  have hsecond := congrArg Prod.snd hmap
  have he := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hinner : (6+carry q (L-2))/10=0 := by omega
  have hhigh : carry q (L-2)=0 := by
    simp [outerTwoNext,outerTwoCarry,hinner] at hsecond
    omega
  have hlow : carry q 2=0 := by
    change (q 1+(q 0+0)/10)/10=0
    rw [hzero,hone]
  have hg : carry q L=0 := by
    have h := hcarry.symm
    rw [hzero,hone,hhigh] at h
    exact h
  exact ⟨hlow,hhigh,hg⟩

/-- The third-predecessor row starts with low carry1 and high carry0 at
column2. Both follow from its actual[2,12] to[5,4] transition. -/
theorem actual_two_twelve_to_five_four_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2≤L)
    (hzero : q 0=2) (hone : q 1=12)
    (hnextZero : nextColumns q L 0=5) (hnextOne : nextColumns q L 1=4) :
    carry q 2=1 ∧ carry q (L-2)=0 ∧ carry q L=0 := by
  obtain ⟨hmap,hcarry⟩ := outer_two_actual_transition q L ha hL
  rw [hzero,hone,hnextZero,hnextOne] at hmap
  have hsecond := congrArg Prod.snd hmap
  have he := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hinner : (12+carry q (L-2))/10=1 := by omega
  have hhigh : carry q (L-2)=0 := by
    simp [outerTwoNext,outerTwoCarry,hinner] at hsecond
    omega
  have hlow : carry q 2=1 := by
    change (q 1+(q 0+0)/10)/10=1
    rw [hzero,hone]
  have hg : carry q L=0 := by
    have h := hcarry.symm
    rw [hzero,hone,hhigh] at h
    exact h
  exact ⟨hlow,hhigh,hg⟩

#print axioms prefix_predecessors_one_six
#print axioms actual_fifth_boundary
#print axioms actual_one_six_to_two_twelve_ports
#print axioms actual_two_twelve_to_five_four_ports
end X07AdaptiveZeros.ExceptionalFifthBoundary
