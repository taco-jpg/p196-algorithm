import P196.Orbit196.NongrowthWindows.OuterEleven.History
import P196.Orbit196.NongrowthWindows.OuterEleven.Consequence
import P196.Orbit196.NongrowthWindows.OuterEleven.SecondThree
import P196.Orbit196.NongrowthWindows.OuterEleven.ResidualComposition
import P196.Orbit196.NongrowthWindows.OuterEleven.ZeroBranch.ThirdProjection
import P196.Orbit196.NongrowthWindows.OuterEleven.Traces.Trace27FourthProjection
import P196.Orbit196.NongrowthWindows.OuterEleven.ZeroBranch.ElevenExclusion
import P196.Orbit196.NongrowthWindows.Predecessors.Prefix17159AfterFive
import P196.Orbit196.NongrowthWindows.Predecessors.OuterOneExtremal

/-!
SOURCE_ONLY. Integrated actual196 zero/two/nine residual interface.
The original9c and zero-eleven-only1c sources/audits remain preserved.
This source reuses accepted Trace27FourthProjection and accepted91 ancestry
and extremal APIs. The zero-eleven exclusion's final strict imported audit
is pending; its original proof build and same-object replay already passed.
The integrated fourteen consumer is assigned to researcher92 by manager79;
researcher4's earlier consumer reservation and contribution are preserved.
All actual-time, canonical-word and seven carry bindings remain unchanged.
No first-palindrome premise is added.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual

open DecimalDigits FoldedDecimal Lychrel196
open OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The same actual196 iterate, its genuine previous iterate, all seven
literal carry decisions, 和 the supplied seventh-output palindrome give
the complete conditional zero/two/nine disjunction. -/
theorem actual196_0001000_residual
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7))) :
    (Q (columnSum d L) L 1 = 0 ∧
      columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      (columnSum d L 2 = 10 ∨ columnSum d L 2 = 11) ∧
      Q (columnSum d L) L 2 ∈ [4,5,6,7,10,13,14,15,16]) ∨
    (Q (columnSum d L) L 1 = 2 ∧
      4 ≤ L ∧ columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      columnSum d L 2 = 15 ∧ columnSum d L 3 ∈ [10,11,14]) ∨
    Q (columnSum d L) L 1 = 9 := by
  have hallowed := OuterElevenHistory.numeric_0001000_allowed
    196 t d L hcan (by omega) hcU hcT hcR hQ hg h0 h1 h2 hpal
  have hres := OuterElevenConsequence.numeric_after_one_residual
    196 t (by decide) ht d L hcan hL hcU hcT hcR hQ hallowed

  have htime : t - 1 + 1 = t := by omega
  have horbit := LychrelCertificates.orbit_add 196 (t - 1) 1
  rw [htime] at horbit
  have hstep : step (orbit 196 (t - 1)) = orbit 196 t := by
    change orbit (orbit 196 (t - 1)) 1 = orbit 196 t
    exact horbit.symm
  obtain ⟨p, W, hp⟩ := canonical_exists
    (orbit 196 (t - 1)) (orbit_positive 196 (by decide) (t - 1))
  have htarget : Canonical (step (orbit 196 (t - 1))) d L := by
    rw [hstep]
    exact hcan
  have hpal7 : Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
    simpa only [
      show t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
      orbit] using hpal
  have hpal8 : Palindrome (step (step (step (step (step (step (step (step (orbit 196 (t - 1)))))))))) := by
    simpa only [hstep] using hpal7
  have hnotEleven := OuterElevenResidualComposition.canonical_successor_no_second_eleven
    (orbit 196 (t - 1)) p d W L hp htarget hL hcU hcT hcR hQ
    hg h0 h1 h2 hpal8

  have hremaining := hres.1
  simp only [OuterElevenConsequence.Remaining, List.mem_cons,
    List.not_mem_nil, or_false] at hremaining
  rcases hremaining with hz | hz | hz | hz | hz | hz
  · obtain ⟨hUzero, hUone, hUtwo, hQtwolist⟩ :=
      OuterElevenZeroThirdProjection.canonical_0001000_zero_third
        (orbit 196 t) d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal7 hz
    have hnotZeroEleven :=
      OuterElevenZeroElevenExclusion.canonical_successor_zero_third_ne_eleven
        (orbit 196 (t - 1)) p d W L hp htarget hL hcU hcT hcR hQ hz
    have hQtworefined :
        Q (columnSum d L) L 2 ∈ [4,5,6,7,10,13,14,15,16] := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false, false_or,
        hnotZeroEleven] using hQtwolist
    exact Or.inl ⟨hz, hUzero, hUone, hUtwo, hQtworefined⟩
  · obtain ⟨hLfour, hUzero, hUone, hUtwo, hUthree⟩ :=
      OuterElevenTrace27FourthProjection.canonical_successor_two_fourth_projection
        (orbit 196 (t - 1)) p d W L hp htarget hL hcU hcT hcR hQ
        hg h0 h1 h2 hpal8 hz
    have hnotNine : columnSum d L 3 ≠ 9 := by
      intro hnine
      exact P196.Direct196Nongrowth.Prefix17159AfterFive.actual196_no_prefix
        t d L hcan ⟨hLfour, hUzero, hUone, hUtwo, hnine⟩
    have hUthreeRefined : columnSum d L 3 ∈ [10,11,14] := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false, false_or,
        hnotNine] using hUthree
    exact Or.inr (Or.inl ⟨hz, hLfour, hUzero, hUone, hUtwo, hUthreeRefined⟩)
  · exact False.elim (OuterElevenSecondThree.numeric_after_one_three_impossible
      196 t (by decide) ht d L hcan hL hcU hcT hcR hQ hz)
  · exact Or.inr (Or.inr hz)
  · exact False.elim (hnotEleven hz)
  · obtain ⟨hUone, hUtwo, _, _, _, hUhigh, hThigh, _⟩ := hres.2 hz
    have hU : Admissible L (columnSum d L) :=
      NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
    have hUzero := (outer_chain (columnSum d L) L hU hL hcU hcT hcR hQ).1
    obtain ⟨hLeight, hUlarge⟩ :=
      P196.Direct196Nongrowth.OuterOneExtremal.actual196_extremal
        t ht d L hcan hL hUzero (by omega)
    have hUsmall := fourteen_fourth_small (columnSum d L) L hU (by omega)
      hcU hcT hcR hQ hUone hUtwo hUhigh hThigh
    omega

#print axioms actual196_0001000_residual
end P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual
