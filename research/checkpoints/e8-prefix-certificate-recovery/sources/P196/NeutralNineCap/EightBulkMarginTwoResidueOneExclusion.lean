import P196.NeutralNineCap.EightBulkFifteenPrefixExclusion
import P196.NeutralNineCap.EightBulkMarginTwoResidueOneRemaining

/-!
SOURCE ONLY, UNCOMPILED.
The exact original right-anchored even-n residue-one hypotheses are kept.
The two retained actual phase-thirteen profiles are contradicted by their
same-history phase15 and phase22 crops and odd entering reverse ports.
No abstract path, interval occurrence, map union or Carry suffix is assumed.
-/
namespace NeutralNineCap.EightBulkMarginTwoResidueOneExclusion

open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkFifteenPrefixExclusion
open NeutralNineCap.EightBulkMarginTwoResidueOneRemaining

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

theorem returning_even_margin_two_residue_one_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (n : Nat) (hn : 3≤n) (hanchor : 2+n+3=(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)
    (heven : n%2=0)
    (hleading : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=15)
    (hresidue : cell (fullRow k R 6) 10%9=1) : False := by
  have profile := returning_even_margin_two_residue_one_surviving_clock
    k R hk h n hn hanchor hrun heven hleading hresidue
  apply returning_phase_thirteen_two_fifteen_profiles_impossible k R hk h (by omega)
  rcases profile with ⟨_head,_a11,_b11,a,b,c,_port⟩ |
    ⟨_head,_a11,_b11,a,b,c,_port⟩
  · exact Or.inl ⟨a,b,c⟩
  · exact Or.inr ⟨a,b,c⟩

#print axioms returning_even_margin_two_residue_one_impossible
end NeutralNineCap.EightBulkMarginTwoResidueOneExclusion
