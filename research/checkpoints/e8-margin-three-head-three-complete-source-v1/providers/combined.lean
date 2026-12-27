import P196.NeutralNineCap.EightBulkMarginTwoResidueOneExclusion
import P196.NeutralNineCap.EightBulkMarginTwoEvenCertificates
import P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates
import P196.NeutralNineCap.EightBulkRightAnchoredMarginTwoExclusion
import P196.NeutralNineCap.EightBulkThreeEighteenEntry

/-!
SOURCE ONLY, UNCOMPILED.
The first actual FourEdge label is identified before the even word's
existential parameter is used. All parity and residue branches come from
the exact imported interfaces on the same positive return.
The final margin statements retain the supplied interval and anchor.
They do not assert that such an interval occurs or that its head is7/15.
-/
namespace NeutralNineCap.EightBulkRightAnchoredMarginTwoCombinedExclusion

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkFourEdgeLocalCycles
open NeutralNineCap.EightBulkAnchoredFourEdgeCertificates
open NeutralNineCap.EightBulkRightAnchoredMarginTwoFiveState
open NeutralNineCap.EightBulkRightAnchoredMarginTwoEvenStates
open NeutralNineCap.EightBulkMarginTwoEvenCertificates
open NeutralNineCap.EightBulkMarginTwoResidueOneExclusion
open NeutralNineCap.EightBulkRightAnchoredMarginTwoExclusion
open NeutralNineCap.EightBulkThreeEighteenEntry
open NeutralNineCap.EightBulkLeftBoundaryCropClock

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem four_edge_label_unique
    (s t : FourEdgeState) (d e : Nat)
    (hd : FourEdgeStep s t d) (he : FourEdgeStep s t e) : d=e := by
  rcases hd with ⟨_lo2,_hi2,_row2,_lo3,_hi3,_lo4,_hi4,_lo5,_hi5,hd⟩
  rcases he with ⟨_lo2,_hi2,_row2,_lo3,_hi3,_lo4,_hi4,_lo5,_hi5,he⟩
  exact hd.symm.trans he

theorem returning_margin_two_first_edge_residue
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 3≤(R 0).length) (d : Nat)
    (hstep : FourEdgeStep (marginTwoState k R 0) (marginTwoState k R 1) d) :
    cell (fullRow k R 6) 10%9=d := by
  have raw := (returning_phase_six_four_edge_steps k R hk h 2 1 (by omega)).2
    0 (by decide)
  have actual : FourEdgeStep (marginTwoState k R 0) (marginTwoState k R 1)
      (cell (fullRow k R 6) 10%9) := by
    simpa only [marginTwoState,Nat.add_zero] using raw
  exact four_edge_label_unique _ _ _ _ actual hstep

theorem returning_even_margin_two_seven_or_fifteen_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (heven : n%2=0)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15) :
    False := by
  obtain ⟨d,hd,hseed,hbounded,hsteps,hthree,hfour,hterminal⟩ :=
    returning_even_margin_two_terminal_word
      k R hk h n hn hanchor hrun heven hleading
  have first : FourEdgeStep (marginTwoState k R 0) (marginTwoState k R 1) d := by
    simpa only [Nat.zero_mod,ite_true] using hsteps 0 (by omega)
  have residue : cell (fullRow k R 6) 10%9=d :=
    returning_margin_two_first_edge_residue k R hk h (by omega) d first
  rcases hd with rfl | rfl
  · exact returning_even_margin_two_residue_one_impossible
      k R hk h n hn hanchor hrun heven hleading residue
  · change marginTwoState k R 0∈fourSeeds.map decodeState at hseed
    change (∀ i, i<n+1 →
      FourEdgeStep (marginTwoState k R i) (marginTwoState k R (i+1))
        (if i%2=0 then 4 else 5)) at hsteps
    change FourEdgeStep (marginTwoState k R (n+1))
      (marginTwoState k R (n+2)) 3 at hthree
    exact even_four_interval_word_impossible n hn heven (marginTwoState k R)
      hseed hbounded hsteps hthree hfour hterminal

theorem returning_margin_two_seven_or_fifteen_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15) :
    False := by
  by_cases heven : n%2=0
  · exact returning_even_margin_two_seven_or_fifteen_impossible
      k R hk h n hn hanchor hrun heven hleading
  · have parity_bound : n%2<2 := Nat.mod_lt n (by decide)
    have hodd : n%2=1 := by omega
    exact returning_odd_margin_two_seven_or_fifteen_impossible
      k R hk h n hn hanchor hrun hodd hleading

theorem returning_margin_two_first_cap_remaining_range
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18) :
    cell (fullRow k R 8) 8≤6 ∨
      (10≤cell (fullRow k R 8) 8 ∧ cell (fullRow k R 8) 8≤14) ∨
      cell (fullRow k R 8) 8=16 := by
  have not7 : cell (fullRow k R 8) 8≠7 := by
    intro seven
    exact returning_margin_two_seven_or_fifteen_impossible
      k R hk h n hn hanchor hrun (Or.inl seven)
  have not15 : cell (fullRow k R 8) 8≠15 := by
    intro fifteen
    exact returning_margin_two_seven_or_fifteen_impossible
      k R hk h n hn hanchor hrun (Or.inr fifteen)
  have range := (returning_phase_eight_first_cap_range k R hk h (by omega)).1
  rcases range with small | large <;> omega

theorem returning_right_anchored_seven_or_fifteen_left_margin_three
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3≤n) (hanchor : r+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15) :
    3≤r := by
  have lower := returning_right_anchored_eighteen_left_margin
    k R hk h r n hn hanchor hrun
  by_contra small
  have two : r=2 := by omega
  subst r
  exact returning_margin_two_seven_or_fifteen_impossible
    k R hk h n hn hanchor hrun hleading

theorem returning_right_anchored_eighteen_remaining_cases
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3≤n) (hanchor : r+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) :
    3≤r ∨
      (r=2 ∧
        (cell (fullRow k R 8) 8≤6 ∨
         (10≤cell (fullRow k R 8) 8 ∧ cell (fullRow k R 8) 8≤14) ∨
         cell (fullRow k R 8) 8=16)) := by
  have lower := returning_right_anchored_eighteen_left_margin
    k R hk h r n hn hanchor hrun
  by_cases large : 3≤r
  · exact Or.inl large
  · have two : r=2 := by omega
    subst r
    exact Or.inr ⟨rfl,
      returning_margin_two_first_cap_remaining_range k R hk h n hn hanchor hrun⟩

#print axioms returning_margin_two_first_edge_residue
#print axioms returning_even_margin_two_seven_or_fifteen_impossible
#print axioms returning_margin_two_seven_or_fifteen_impossible
#print axioms returning_margin_two_first_cap_remaining_range
#print axioms returning_right_anchored_seven_or_fifteen_left_margin_three
#print axioms returning_right_anchored_eighteen_remaining_cases
end NeutralNineCap.EightBulkRightAnchoredMarginTwoCombinedExclusion
