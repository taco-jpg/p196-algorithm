import P196.N228SpatialEightB.ShortBaseSmall
import P196.N228SpatialEightB.ShortBases.Cut0
import P196.N228SpatialEightB.ShortBases.Cut1
import P196.N228SpatialEightB.ShortBases.Cut2
import P196.N228SpatialEightB.ShortBases.Cut3

/-! The remaining short-cap obligation is explicit literal-prefix membership.
All numerical checks use complete acceptance, not a projected substitute. -/
namespace N228SpatialEightB
open ShortBases
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def shortBaseDomain (s k : Nat) : List (List Nat) :=
  match s,k with
  | 0,3 => cut0Depth3
  | 0,4 => cut0Depth4
  | 0,5 => cut0Depth5
  | 0,6 => cut0Depth6
  | 1,3 => cut1Depth3
  | 1,4 => cut1Depth4
  | 1,5 => cut1Depth5
  | 1,6 => cut1Depth6
  | 2,3 => cut2Depth3
  | 2,4 => cut2Depth4
  | 2,5 => cut2Depth5
  | 2,6 => cut2Depth6
  | 3,3 => cut3Depth3
  | 3,4 => cut3Depth4
  | 3,5 => cut3Depth5
  | 3,6 => cut3Depth6
  | _,_ => []

theorem shortBaseDomain_checked (s k : Nat) (hs : s<4) (hlo : 3≤k) (hhi : k<7) :
    (shortBaseDomain s k).all (fun p => (List.range 19).all
      (fun z => decide (rightRunB 8 0 s (p++[z])=false)))=true := by
  have hs4 : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by omega
  have hk4 : k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases hs4 with hs|hs|hs|hs <;> rcases hk4 with hk|hk|hk|hk
  · simpa only [hs,hk,shortBaseDomain] using cut0_width4_check
  · simpa only [hs,hk,shortBaseDomain] using cut0_width5_check
  · simpa only [hs,hk,shortBaseDomain] using cut0_width6_check
  · simpa only [hs,hk,shortBaseDomain] using cut0_width7_check
  · simpa only [hs,hk,shortBaseDomain] using cut1_width4_check
  · simpa only [hs,hk,shortBaseDomain] using cut1_width5_check
  · simpa only [hs,hk,shortBaseDomain] using cut1_width6_check
  · simpa only [hs,hk,shortBaseDomain] using cut1_width7_check
  · simpa only [hs,hk,shortBaseDomain] using cut2_width4_check
  · simpa only [hs,hk,shortBaseDomain] using cut2_width5_check
  · simpa only [hs,hk,shortBaseDomain] using cut2_width6_check
  · simpa only [hs,hk,shortBaseDomain] using cut2_width7_check
  · simpa only [hs,hk,shortBaseDomain] using cut3_width4_check
  · simpa only [hs,hk,shortBaseDomain] using cut3_width5_check
  · simpa only [hs,hk,shortBaseDomain] using cut3_width6_check
  · simpa only [hs,hk,shortBaseDomain] using cut3_width7_check

theorem no_short_right_caps228_of_root_memberships
    (R : Nat → List Nat) (s : Nat) (hs : s<4) (hn : (R 0).length<8)
    (hmem : ∀ k, 3≤k → k<7 → (R 0).length=k+1 →
      (R 0).take k ∈ shortBaseDomain s k) : ¬RightCaps228 R s := by
  by_cases hsmall : (R 0).length≤3
  · exact no_right_caps228_width_le_three R s hs hsmall
  · let k := (R 0).length-1
    have hlo : 3≤k := by dsimp only [k]; omega
    have hhi : k<7 := by dsimp only [k]; omega
    have heq : (R 0).length=k+1 := by dsimp only [k]; omega
    exact no_right_caps228_of_prefix_base (shortBaseDomain s k) R s k heq
      (hmem k hlo hhi heq) (shortBaseDomain_checked s k hs hlo hhi)

#print axioms shortBaseDomain_checked
#print axioms no_short_right_caps228_of_root_memberships
end N228SpatialEightB
