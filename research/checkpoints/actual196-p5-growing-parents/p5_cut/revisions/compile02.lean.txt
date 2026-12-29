import P196.Direct196Nongrowth.ThreeTwelveFiveObstruction
import P196.Direct196Nongrowth.SevenFourTwelveRParents
import P196.Direct196Nongrowth.FiveFourFifteenIncomingGrowing
import P5GrowingThreeRowChain

namespace P196.Direct196Nongrowth.P5AfterFiveExclusion
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization DecimalZeroGap
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.ThreeTwelveFiveObstruction
open P196.Direct196Nongrowth.SevenFourTwelveRParents
open P196.Direct196Nongrowth.FourteenNineFiveQParents
open P196.Direct196Nongrowth.FiveFourFifteenIncomingGrowing
open P196.Direct196Nongrowth.PFiveFourFifteenNineGrowing
open P196.Direct196Nongrowth.P5GrowingThreeRowChain
set_option autoImplicit false
set_option Elab.async false

theorem numeric_after_three_no_seven_four_twelve
    (n t : Nat) (hn : 0<n) (ht : 3≤t) (r : Nat → Nat) (L : Nat)
    (hr : Canonical (orbit n t) r L) :
    ¬ Prefix (columnSum r L) L 7 4 12 := by
  intro hPrefix
  obtain ⟨s,N,hs⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
  obtain ⟨hL5,hNL,_,_,hS⟩ := canonical_seven_four_twelve_s_parents
    n t (by omega) s r N L hs hr hPrefix.1 hPrefix.2
  apply numeric_after_two_no_three_twelve_five n (t-1) hn (by omega) s N hs
  exact ⟨by omega,hS.2.1,hS.2.2.1,hS.2.2.2.1⟩

theorem numeric_after_four_no_q_target
    (n t : Nat) (hn : 0<n) (ht : 4≤t) (q : Nat → Nat) (L : Nat)
    (hq : Canonical (orbit n t) q L) (hL : 5≤L) :
    ¬ QTarget (columnSum q L) := by
  intro hTarget
  rcases hTarget with ⟨h0,h1,h2,hTail⟩
  obtain ⟨r,N,hr⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
  obtain ⟨hL9,hNL,_,_,hR⟩ := canonical_fourteen_nine_five_r_parents
    n t (by omega) r q N L (columnSum q L 3) (columnSum q L 4)
    hr hq hL hTail ⟨h0,h1,h2,rfl,rfl⟩
  apply numeric_after_three_no_seven_four_twelve n (t-1) hn (by omega) r N hr
  exact ⟨by omega,hR.2.1,hR.2.2.1,hR.2.2.2.1⟩

/-- Growth follows from the checked incoming-growth theorem. -/
theorem numeric_after_five_no_p5
    (n t : Nat) (hn : 0<n) (ht : 5≤t) (p : Nat → Nat) (L z : Nat)
    (hp : Canonical (orbit n t) p L) (hL : 5≤L) (hz : z=13 ∨ z=14) :
    ¬ (columnSum p L 0=5 ∧ columnSum p L 1=4 ∧
      columnSum p L 2=15 ∧ columnSum p L 3=9 ∧ columnSum p L 4=z) := by
  intro hWord
  obtain ⟨q,N,hq⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
  have hIncoming := five_four_fifteen_incoming_growing n t hn (by omega)
    q p N L hq hp (by omega) ⟨hWord.1,hWord.2.1,hWord.2.2.1⟩
  have hGrow : carry (columnSum q N) N=1 := hIncoming.2.2.1
  obtain ⟨_,hN8,_,_,_,_,hProfile⟩ := canonical_supplied_growing_q_profile
    n t (by omega) q p N L z hq hp hL hz hGrow hWord
  exact numeric_after_four_no_q_target n (t-1) hn (by omega) q N hq (by omega)
    (growing_profile_q_target (columnSum q N) N z hProfile)

/-- Literal196 specialization with the supplied canonical row retained. -/
theorem decimal196_after_five_no_p5
    (t : Nat) (ht : 5≤t) (p : Nat → Nat) (L z : Nat)
    (hp : Canonical (orbit 196 t) p L) (hL : 5≤L) (hz : z=13 ∨ z=14) :
    ¬ (columnSum p L 0=5 ∧ columnSum p L 1=4 ∧
      columnSum p L 2=15 ∧ columnSum p L 3=9 ∧ columnSum p L 4=z) :=
  numeric_after_five_no_p5 196 t (by decide) ht p L z hp hL hz

#print axioms numeric_after_three_no_seven_four_twelve
#print axioms numeric_after_four_no_q_target
#print axioms numeric_after_five_no_p5
#print axioms decimal196_after_five_no_p5
end P196.Direct196Nongrowth.P5AfterFiveExclusion
