import P196.Orbit196.NongrowthWindows.OuterEleven.ForwardPrefix
import P196.Orbit196.NongrowthWindows.OuterEleven.ScalarSupport
import P196.Orbit196.NongrowthWindows.OuterEleven.Traces.Trace36
import P196.Orbit196.NongrowthWindows.Predecessors.OuterOneSupport
import P196.Orbit196.NongrowthWindows.Incoming.SuccessorPrefix1716

/-!
Excluded composition source; native compilation and imported audit are pending.
The predecessor and target are the SAME ordinary numeric step with their actual
canonical widths W and L. U is the target's columnSum; T, R, and Q are its literal
three nongrowth successors at width L. The subsequent1000 path is also literal,
and its palindrome is the eighth output from the original predecessor.
This module treats only Q1=11 and Q1=2. No P196 verdict is asserted.
-/

namespace P196.Actual196NongrowthAdjacency.OuterElevenResidualComposition

open DecimalDigits FoldedDecimal Lychrel196
open OuterElevenSupport OuterElevenScalarSupport OuterElevenThirdColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Reuse the accepted exact scalar support with the SAME physical carries. -/
private theorem physical_second_support (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 3 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11)
    (hallowed : Allowed (Q U L 1)) :
    Support (U 1) (T U L 1) (R U L 1) (Q U L 1)
      (carry U (L - 2)) (carry (T U L) (L - 2))
      (carry (R U L) (L - 2)) := by
  apply (scalar_support_iff _ _ _ _ _ _ _).mp
  rcases second_column_data U L hU hL hcU hcT hcR hQ with
    ⟨ha, hb, hc, hh, hk, hj, h0, he, h1, hf, h2, hg⟩
  exact ⟨ha, hb, hc, hh, hk, hj, h0, he, h1, hf, h2, hg, hallowed⟩

/-- Projection from the existing twelve-case support, without a new enumeration. -/
private theorem eleven_coordinates (a b c h k j : Nat)
    (hs : Support a b c 11 h k j) :
    a = 8 ∧ b = 17 ∧ c = 15 ∧ h = 1 ∧ k = 1 ∧ j = 1 := by
  rcases hs with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals rcases hc with ⟨hca, hcb, hcc, hcz, hch, hck, hcj⟩
  all_goals omega

/-- Projection from the same accepted support for the second coefficient two. -/
private theorem two_coordinates (a b c h k j : Nat)
    (hs : Support a b c 2 h k j) :
    a = 7 ∧ b = 15 ∧ c = 11 ∧ h = 1 ∧ k = 1 ∧ j = 0 := by
  rcases hs with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  all_goals rcases hc with ⟨hca, hcb, hcc, hcz, hch, hck, hcj⟩
  all_goals omega

/-- Canonical transport through the SAME three zero-carry rows, followed by
the frozen forward1000 API. All seven terminal decisions retain their widths. -/
private theorem canonical_forward_cases (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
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
    (hpal : Palindrome (step (step (step (step (step (step (step (n)))))))))
    (hQone : Q (columnSum d L) L 1 = 2 ∨ Q (columnSum d L) L 1 = 11) :
    Q (columnSum d L) L 2 = 7 ∨ Q (columnSum d L) L 2 = 16 := by
  have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
    funext i
    simp only [T, nextColumns, hcU, if_true]
  have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
    funext i
    simp only [R, nextColumns, hcT, if_true]
  have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
    funext i
    simp only [Q, nextColumns, hcR, if_true]
  have hcanT : Canonical (step n) (DecimalDigits.output (columnSum d L)) L :=
    canonical_next_no_overflow n d L hcan hcU
  have hcanR : Canonical (step (step n)) (DecimalDigits.output (T (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step n) (DecimalDigits.output (columnSum d L)) L hcanT
      (by rw [← hTrow]; exact hcT)
    simpa only [← hTrow] using h
  have hcanQ : Canonical (step (step (step n)))
      (DecimalDigits.output (R (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (step n))
      (DecimalDigits.output (T (columnSum d L) L)) L hcanR
      (by rw [← hRrow]; exact hcR)
    simpa only [← hRrow] using h
  have h := OuterElevenForwardPrefix.canonical_1000_third
    (step (step (step n))) (DecimalDigits.output (R (columnSum d L) L)) L hcanQ hL
    (by rw [← hQrow]; exact hg)
    (by rw [← hQrow]; exact h0)
    (by rw [← hQrow]; exact h1)
    (by rw [← hQrow]; exact h2) hpal
    (by rw [← hQrow]; exact hQ)
    (by rw [← hQrow]; exact hQone)
  simpa only [← hQrow] using h.1


/-- A canonical positive predecessor excludes the second value eleven.
Canonical n d W already requires a nonzero leading digit and positive width. -/
theorem canonical_successor_no_second_eleven
    (n : Nat) (d e : Nat → Nat) (W L : Nat)
    (hsource : Canonical n d W)
    (htarget : Canonical (step n) e L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum e L) L = 0)
    (hcT : carry (T (columnSum e L) L) L = 0)
    (hcR : carry (R (columnSum e L) L) L = 0)
    (hQ : Q (columnSum e L) L 0 = 11)
    (hg : carry (Q (columnSum e L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum e L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum e L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum e L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (step (step (step (step (step (step (step (step (n)))))))))) :
    Q (columnSum e L) L 1 ≠ 11 := by
  intro hQone
  let U := columnSum e L
  change Q U L 1 = 11 at hQone
  have hU : Admissible L U :=
    NormalizationBridge.canonical_admissible (step n) e L htarget
  have hzero : U 0 = 1 := (outer_chain U L hU hL hcU hcT hcR hQ).1
  have hallowed : Allowed (Q U L 1) := by rw [hQone]; decide
  have hs := physical_second_support U L hU hL hcU hcT hcR hQ hallowed
  have hs11 : Support (U 1) (T U L 1) (R U L 1) 11
      (carry U (L - 2)) (carry (T U L) (L - 2))
      (carry (R U L) (L - 2)) := by
    simpa only [hQone] using hs
  obtain ⟨hUone, hTone, hRone, hUhigh2, hThigh2, hRhigh2⟩ :=
    eleven_coordinates _ _ _ _ _ _ hs11
  have ht : ThirdData (U 1) (T U L 1) (R U L 1)
      (carry U (L - 2)) (carry (T U L) (L - 2))
      (carry (R U L) (L - 2)) (U 2) (T U L 2) (R U L 2) (Q U L 2)
      (carry U (L - 3)) (carry (T U L) (L - 3))
      (carry (R U L) (L - 3)) :=
    third_column_data U L hU hL hcU hcT hcR hQ
  rw [hUone, hTone, hRone, hUhigh2, hThigh2, hRhigh2] at ht
  have hforward : Q U L 2 = 7 ∨ Q U L 2 = 16 :=
    canonical_forward_cases (step n) e L htarget hL hcU hcT hcR hQ
      hg h0 h1 h2 hpal (Or.inr hQone)
  have hthird := OuterElevenForwardPrefix.eleven_third_of_backward_data
    (U 2) (T U L 2) (R U L 2) (Q U L 2)
    (carry U (L - 3)) (carry (T U L) (L - 3))
    (carry (R U L) (L - 3)) ht hforward
  have hUtwo : U 2 = 18 := hthird.1
  have hincoming := P196.Direct196Nongrowth.OuterOneSupport.canonical_output_support
    n d e W L hsource htarget hL hzero
  change P196.Direct196Nongrowth.OuterOneSupport.Support (U 1) (U 2) at hincoming
  rw [hUone, hUtwo] at hincoming
  rcases hincoming with ⟨hbad, _, _⟩ | ⟨_, _, _, _, hbound⟩ <;> omega

/-- The same genuine incoming step rules out the forward16 alternative.
The accepted1716 width bound is proved before Trace36 uses physical column3. -/
theorem canonical_successor_two_forces_third_seven
    (n : Nat) (d e : Nat → Nat) (W L : Nat)
    (hsource : Canonical n d W)
    (htarget : Canonical (step n) e L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum e L) L = 0)
    (hcT : carry (T (columnSum e L) L) L = 0)
    (hcR : carry (R (columnSum e L) L) L = 0)
    (hQ : Q (columnSum e L) L 0 = 11)
    (hg : carry (Q (columnSum e L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum e L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum e L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum e L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (step (step (step (step (step (step (step (step (n))))))))))
    (hQone : Q (columnSum e L) L 1 = 2) :
    Q (columnSum e L) L 2 = 7 := by
  let U := columnSum e L
  change Q U L 1 = 2 at hQone
  have hU : Admissible L U :=
    NormalizationBridge.canonical_admissible (step n) e L htarget
  have hzero : U 0 = 1 := (outer_chain U L hU hL hcU hcT hcR hQ).1
  have hallowed : Allowed (Q U L 1) := by rw [hQone]; decide
  have hs := physical_second_support U L hU hL hcU hcT hcR hQ hallowed
  have hs2 : Support (U 1) (T U L 1) (R U L 1) 2
      (carry U (L - 2)) (carry (T U L) (L - 2))
      (carry (R U L) (L - 2)) := by
    simpa only [hQone] using hs
  obtain ⟨hUone, hTone, hRone, hUhigh2, hThigh2, hRhigh2⟩ :=
    two_coordinates _ _ _ _ _ _ hs2
  have ht : ThirdData (U 1) (T U L 1) (R U L 1)
      (carry U (L - 2)) (carry (T U L) (L - 2))
      (carry (R U L) (L - 2)) (U 2) (T U L 2) (R U L 2) (Q U L 2)
      (carry U (L - 3)) (carry (T U L) (L - 3))
      (carry (R U L) (L - 3)) :=
    third_column_data U L hU hL hcU hcT hcR hQ
  rw [hUone, hTone, hRone, hUhigh2, hThigh2, hRhigh2] at ht
  have hforward : Q U L 2 = 7 ∨ Q U L 2 = 16 :=
    canonical_forward_cases (step n) e L htarget hL hcU hcT hcR hQ
      hg h0 h1 h2 hpal (Or.inl hQone)
  have hthird := OuterElevenForwardPrefix.two_third_of_backward_data
    (U 2) (T U L 2) (R U L 2) (Q U L 2)
    (carry U (L - 3)) (carry (T U L) (L - 3))
    (carry (R U L) (L - 3)) ht hforward
  rcases hthird with hseven | hsixteen
  · rcases hseven with ⟨_, _, _, hresult, _, _, _⟩
    exact hresult
  · rcases hsixteen with ⟨hUtwo, hTtwo, _, _, hUhigh3, _, hRhigh3⟩
    obtain ⟨hLfive, hfourth⟩ :=
      SuccessorPrefix1716.canonical_output_fourth_le_nine
        n d e W L hsource htarget hL hzero hUone hUtwo
    exact False.elim (trace36_fourth_contradiction U L hU (by omega)
      hcU hcT hcR hQ hUone hUtwo hTone hTtwo hUhigh3 hRhigh3 hfourth)

#print axioms canonical_successor_no_second_eleven
#print axioms canonical_successor_two_forces_third_seven

end P196.Actual196NongrowthAdjacency.OuterElevenResidualComposition
