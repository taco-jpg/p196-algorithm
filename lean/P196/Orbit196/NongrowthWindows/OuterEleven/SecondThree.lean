import P196.Orbit196.NongrowthWindows.OuterEleven.Support
import P196.Orbit196.NongrowthWindows.OuterEleven.ScalarSupport
import P196.Orbit196.NongrowthWindows.OuterEleven.ThirdColumn
import P196.Orbit196.NongrowthWindows.Predecessors.OuterOneSupport

/-!
Excluded source continuation. No native acceptance yet.
The earlier complete coefficient row is the SAME positive successor to
which researcher91's incoming support applies. Three prior zero terminal
carries remain explicit. No future growth or palindrome is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenSecondThree

open DecimalDigits FoldedDecimal Lychrel196
open OuterElevenSupport OuterElevenScalarSupport OuterElevenThirdColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem scalar_three_impossible
    (a b c h k j x y v w hn kn jn : Nat)
    (hs : Support a b c 3 h k j)
    (hd : ThirdData a b c h k j x y v w hn kn jn)
    (hincoming : P196.Direct196Nongrowth.OuterOneSupport.Support a x) :
    False := by
  have hfixed : a = 7 ∧ b = 15 ∧ c = 11 ∧ h = 1 ∧ k = 1 ∧ j = 1 := by
    rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
    all_goals rcases hs with ⟨ha, hb, hc, hz, hh, hk, hj⟩
    all_goals first | exact ⟨ha, hb, hc, hh, hk, hj⟩ | omega
  rcases hfixed with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx16 : x ≤ 16 := by
    rcases hincoming with ⟨hz, _h9, _h18⟩ |
      ⟨_h1, _h10, _hlo, _h18, hhi⟩ <;> omega
  rcases hd with ⟨hx, hy, hv, hhn, hkn, hjn, hh, hey, hk, hev, hj, hew⟩
  change y = x % 10 + (x + hn) % 10 at hey
  change v = (y + 1) % 10 + (y + kn) % 10 at hev
  omega

/-- The exact original support relation excludes the three second-column
case under the same physical three-step history. -/
theorem physical_three_impossible (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 3 ≤ L)
    (hcU : carry U L = 0)
    (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hQ : Q U L 0 = 11)
    (hthree : Q U L 1 = 3)
    (hincoming : P196.Direct196Nongrowth.OuterOneSupport.Support (U 1) (U 2)) :
    False := by
  have hallowed : Allowed (Q U L 1) := by
    rw [hthree]
    decide
  have hs : ScalarData (U 1) (T U L 1) (R U L 1) (Q U L 1)
      (carry U (L - 2)) (carry (T U L) (L - 2))
      (carry (R U L) (L - 2)) := by
    rcases second_column_data U L hU hL hcU hcT hcR hQ with
      ⟨ha, hb, hc, hh, hk, hj, h0, he, h1, hf, h2, hg⟩
    exact ⟨ha, hb, hc, hh, hk, hj, h0, he, h1, hf, h2, hg, hallowed⟩
  have ht : ThirdData (U 1) (T U L 1) (R U L 1)
      (carry U (L - 2)) (carry (T U L) (L - 2))
      (carry (R U L) (L - 2)) (U 2) (T U L 2) (R U L 2) (Q U L 2)
      (carry U (L - 3)) (carry (T U L) (L - 3))
      (carry (R U L) (L - 3)) :=
    third_column_data U L hU hL hcU hcT hcR hQ
  have hsupport := (scalar_support_iff _ _ _ _ _ _ _).mp hs
  rw [hthree] at hsupport
  exact scalar_three_impossible _ _ _ _ _ _ _ _ _ _ _ _ _ hsupport ht hincoming

/-- The complete canonical ordinary predecessor supplies incoming support. -/
theorem canonical_three_impossible
    (n : Nat) (d e : Nat → Nat) (W L : Nat)
    (hsource : Canonical n d W)
    (htarget : Canonical (step n) e L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum e L) L = 0)
    (hcT : carry (T (columnSum e L) L) L = 0)
    (hcR : carry (R (columnSum e L) L) L = 0)
    (hQ : Q (columnSum e L) L 0 = 11)
    (hthree : Q (columnSum e L) L 1 = 3) :
    False := by
  have hU := NormalizationBridge.canonical_admissible (step n) e L htarget
  have hzero := (outer_chain (columnSum e L) L hU hL hcU hcT hcR hQ).1
  have hincoming :=
    P196.Direct196Nongrowth.OuterOneSupport.canonical_output_support
      n d e W L hsource htarget hL hzero
  exact physical_three_impossible (columnSum e L) L hU hL
    hcU hcT hcR hQ hthree hincoming

/-- The earlier physical row belongs to the supplied positive ordinary
orbit after at least one step. The target Q is three steps later. -/
theorem numeric_after_one_three_impossible
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (e : Nat → Nat) (L : Nat)
    (htarget : Canonical (orbit n t) e L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum e L) L = 0)
    (hcT : carry (T (columnSum e L) L) L = 0)
    (hcR : carry (R (columnSum e L) L) L = 0)
    (hQ : Q (columnSum e L) L 0 = 11)
    (hthree : Q (columnSum e L) L 1 = 3) :
    False := by
  have hU := NormalizationBridge.canonical_admissible (orbit n t) e L htarget
  have hzero := (outer_chain (columnSum e L) L hU hL hcU hcT hcR hQ).1
  have hincoming :=
    P196.Direct196Nongrowth.OuterOneSupport.numeric_after_one_support
      n t hn ht e L htarget hL hzero
  exact physical_three_impossible (columnSum e L) L hU hL
    hcU hcT hcR hQ hthree hincoming

#print axioms physical_three_impossible
#print axioms canonical_three_impossible
#print axioms numeric_after_one_three_impossible
end P196.Actual196NongrowthAdjacency.OuterElevenSecondThree
