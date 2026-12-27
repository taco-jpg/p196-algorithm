import P196.Actual196BSecondNongrowingRootOneLowSixteenElevenTransport
import P196.Actual196BSecondNongrowingRootOneLowTenNineFifthObstruction

/-!
The five-step actual transport ends in the now excluded fifth-column family.
This is an exact application of two independently recorded source candidates.
No source witness is reselected and no finite inverse search is performed.
Strict compilation and independent review remain pending.
-/
namespace Actual196BSecondNongrowingRootOneLowSixteenElevenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196BSecondNongrowingRootOneLowSixteenElevenTransport
open Actual196BSecondNongrowingRootOneLowTenNineFifthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The bounded fifth-column branch cannot occur after eleven actual steps. -/
theorem actual_sixteen_eleven_eleven_eight_bounded_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 11 ≤ t) (hL : 5 ≤ L) (hlo : 2 ≤ u) (hhi : u ≤ 18)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [16,11,11,8,u]) : False := by
  have hL6 := sixteen_eleven_eleven_eight_width
    (columnSum d L) L u (canonical_admissible _ _ _ hd) hL hp
  obtain ⟨e1,v1,_he1,_hw1,_hm1,_hc1,_hlo1,_hhi1,_hp1,hrest1⟩ :=
    actual_sixteen_eleven_eleven_eight_five_steps
      t L u d (by omega) hL hlo hhi hd hp
  obtain ⟨e2,v2,_he2,_hw2,_hm2,_hc2,_hlo2,_hhi2,_hp2,hrest2⟩ := hrest1
  obtain ⟨e3,v3,_he3,_hw3,_hm3,_hc3,_hlo3,_hhi3,_hp3,hrest3⟩ := hrest2
  obtain ⟨e4,v4,_he4,_hw4,_hm4,_hc4,hlo4,hhi4,_hp4,hrest4⟩ := hrest3
  obtain ⟨e5,K,c,r,he5,hK,_hw5,_hm5,_hc5,hc,hr,hp5⟩ := hrest4
  have hshift : v4-4+9*r = 6+(v4-10)+9*r := by omega
  rw [hshift] at hp5
  exact actual_ten_nine_four_fifth_impossible
    (t-5) K c (v4-10) r e5 (by omega) (by omega) hc (by omega) hr he5 hp5

#print axioms actual_sixteen_eleven_eleven_eight_bounded_impossible

end Actual196BSecondNongrowingRootOneLowSixteenElevenObstruction
