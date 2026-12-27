import P196.Actual196BSecondNongrowingRootOneLowFifthHighPortSuffix
import P196.Actual196BSecondNongrowingRootOneLowFifthZeroWidth
import P196.Actual196BSecondNongrowingRootOneLowNonzeroFifthObstruction

/-!
Close the two remaining fifth-column choices of the earlier actual
[5,1,16,4,0] branch. The retained transport supplies the same canonical
predecessor at t-2. Admissible reflection supplies the width needed for
the subsequent obstruction, so no width premise is imposed on the result.
Independent source review and strict Lean compilation remain pending.
-/
namespace Actual196BSecondNongrowingRootOneLowFifthZeroObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization SevenColumnProjection
open Actual196BSecondNongrowingRootOneLowNonzeroFifthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Extend the retained width bound by the next reflected pair. -/
private theorem five_one_sixteen_four_zero_width_eight
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : wordPrefix q 5 = [5,1,16,4,0]) : 8 ≤ L := by
  have hL : 7 ≤ L :=
    Actual196BSecondNongrowingRootOneLowFifthZeroWidth.five_one_sixteen_four_zero_width
      q L ha hp
  have h2 := congrArg (fun w : List Nat => w.getD 2 0) hp
  have h4 := congrArg (fun w : List Nat => w.getD 4 0) hp
  change q 2 = 16 at h2
  change q 4 = 0 at h4
  by_cases hbig : 8 ≤ L
  · exact hbig
  · have hseven : L = 7 := by omega
    subst L
    have hs := ha.2.2.2.1 2 (by decide)
    change q 2 = q 4 at hs
    omega

/-- The whole displayed actual five-column branch is excluded after time seventeen. -/
theorem actual_five_one_sixteen_four_zero_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 17 ≤ t)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [5,1,16,4,0]) : False := by
  have hL : 8 ≤ L :=
    five_one_sixteen_four_zero_width_eight (columnSum d L) L
      (canonical_admissible _ _ _ hd) hp
  obtain ⟨e,K,_he,hK,_hw1,_hm1,_hc1,_hp1,
      g,H,hg,hH,_hw2,_hm2,_hc2,hshape,_rest⟩ :=
    Actual196BSecondNongrowingRootOneLowFifthHighPortSuffix.actual_five_one_sixteen_four_zero_two_ports_fixed
      t L d (by omega) (by omega) hd hp
  obtain ⟨c,hc,hpg⟩ := hshape
  exact actual_eleven_eight_eighteen_two_fifth_impossible
    c (t-2) H g hc (by omega) (by omega) hg hpg

#print axioms actual_five_one_sixteen_four_zero_impossible

end Actual196BSecondNongrowingRootOneLowFifthZeroObstruction
