import P196.X07AdaptiveZeros.PhaseThreePrefix

/-!
The saved width-three forward invariant excludes every prefix [12,0,c].
Its already checked closure, together with the actual phase-sixteen prefix,
therefore excludes outer pair (12,0) at every later regular-family time.
This is a consumer of the existing closure certificate; no reachability
search, rank search, or replacement transition system is introduced.
-/
namespace X07AdaptiveZeros.OuterTwelveZeroExclusion

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open SevenColumnProjection SevenColumn.Certificate
open Agent124.CodeCert Agent124.Forward Agent124.FwdW3
open X07AdaptiveZeros.OuterThreeReachable
set_option Elab.async false
set_option maxRecDepth 10000

/-- Nineteen direct lookups in the existing accepted closure table. -/
theorem twelve_zero_lookup :
    ∀ c : Fin 19, lookupC fset (wordCode [12,0,c.val])=none := by
  decide +kernel

theorem phase16_membership : Mem fset phase16Prefix := by
  show (lookupC fset 9947).isSome=true
  decide +kernel

theorem twelve_zero_not_mem (c : Nat) (hc : c≤18) :
    ¬Mem fset [12,0,c] := by
  have hn := twelve_zero_lookup ⟨c,by omega⟩
  unfold Mem
  rw [hn]
  decide

/-- The existing actual-trajectory invariant specialized to the phase prefix. -/
theorem phase16_prefix_invariant (q : Nat → Nat) (L h : Nat)
    (ha : Admissible L q) (hL : 3≤L)
    (hp : wordPrefix q 3=phase16Prefix) :
    Mem fset (wordPrefix (iterPairs q L h).2 3) := by
  apply Agent124.Forward.invariant (by decide) (by decide)
    Agent124.FwdW3.closed q L ha hL
  rw [hp]
  exact phase16_membership

/-- Every actual trajectory starting with [8,10,10] avoids this outer pair. -/
theorem no_twelve_zero_of_phase16_prefix (q : Nat → Nat) (L h : Nat)
    (ha : Admissible L q) (hL : 3≤L)
    (hp : wordPrefix q 3=phase16Prefix) :
    ¬((iterPairs q L h).2 0=12 ∧ (iterPairs q L h).2 1=0) := by
  intro he
  have hm := phase16_prefix_invariant q L h ha hL hp
  have ht := CarryHistory.iterPairs_admissible q L h ha
  have hw := Agent124.Forward.iterPairs_width_ge q L h
  have hc : (iterPairs q L h).2 2≤18 := ht.2.2.1 2 (by omega)
  change Mem fset [(iterPairs q L h).2 0,(iterPairs q L h).2 1,
    (iterPairs q L h).2 2] at hm
  rw [he.1,he.2] at hm
  exact twelve_zero_not_mem _ hc hm

/-- The scale-barrier outer source is absent from the actual regular orbit. -/
theorem regular_no_twelve_zero (r h : Nat) (hr : 20≤r) :
    ¬((iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0=12 ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 1=0) := by
  apply no_twelve_zero_of_phase16_prefix (regularColumns r)
    (phaseWord 16 r).length h (regular_admissible r)
  · rw [phase16_length r (by omega)]
    omega
  · exact PhaseThreePrefix.regular_three_prefix r hr

theorem regular_outer_pair_ne_twelve_zero (r h : Nat) (hr : 20≤r) :
    ((iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0,
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 1) ≠ (12,0) := by
  intro he
  exact regular_no_twelve_zero r h hr
    ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

/-- A neighbouring outer pair is already present in the saved closure. -/
theorem allowed_twelve_lookup : (lookupC fset 11226).isSome=true := by
  decide +kernel

/-- Existing strong connectivity supplies this relaxed path, without a search. -/
theorem phase16_reaches_twelve_one_sixteen :
    Sprint.Agent03.Reach phase16Prefix [12,1,16] := by
  have hclosed : Sprint.Agent02.ClosedK 3 (Sprint.Agent03.Reach phase16Prefix) := by
    intro w hw _ _ e he
    exact Sprint.Agent03.Reach.step e (by omega) hw
  have hstart : Sprint.Agent03.Reach phase16Prefix (decode 9947) := by
    change Sprint.Agent03.Reach phase16Prefix phase16Prefix
    exact Sprint.Agent03.Reach.refl
  have h := Sprint.Agent02.W3.fset_connected
    (c₁:=9947) (c₂:=11226) hclosed phase16_membership allowed_twelve_lookup hstart
  change Sprint.Agent03.Reach phase16Prefix [12,1,16] at h
  exact h

/-- Only the initial prefix is identified with an ordinary regular word.
The later reachability statement is in the existing binary-carry relaxation. -/
theorem regular_prefix_reaches_twelve_one_sixteen (r : Nat) (hr : 20≤r) :
    Sprint.Agent03.Reach (wordPrefix (regularColumns r) 3) [12,1,16] := by
  rw [PhaseThreePrefix.regular_three_prefix r hr]
  exact phase16_reaches_twelve_one_sixteen

#print axioms twelve_zero_lookup
#print axioms phase16_membership
#print axioms twelve_zero_not_mem
#print axioms phase16_prefix_invariant
#print axioms no_twelve_zero_of_phase16_prefix
#print axioms regular_no_twelve_zero
#print axioms regular_outer_pair_ne_twelve_zero
#print axioms allowed_twelve_lookup
#print axioms phase16_reaches_twelve_one_sixteen
#print axioms regular_prefix_reaches_twelve_one_sixteen
end X07AdaptiveZeros.OuterTwelveZeroExclusion

