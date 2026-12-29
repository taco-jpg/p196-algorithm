import P196.Actual196FourteenSourceEighteenNongrowingReturn
import P196.Actual196FourteenSourceEighteenOneGrowing

/-!
Compose the checked common return with the checked growing-branch refinement.
All older mathematical components are reused through their exact imports.
The residual remains an actual canonical row with its original ancestry.
-/
namespace Actual196FourteenSourceEighteenTerminalReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open Actual196FourteenSourceEighteenNongrowingReturn
open Actual196FourteenSourceEighteenOneGrowing

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def RefinedGrowingResidual (t L r : Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-2)) e K ∧ K+1 = L ∧ 4 ≤ K ∧
    SixNineNineGrowingRefinedHistory (t-2) K r 1 e

theorem refine_growing_residual (t L r : Nat)
    (history : OneGrowingResidual t L r) :
    RefinedGrowingResidual t L r := by
  obtain ⟨e,K,he,hKL,hK,hcases⟩ := history
  exact ⟨e,K,he,hKL,hK,
    actual_six_nine_nine_growing_refined_history (t-2) K r 1 e hK he hcases⟩

theorem refined_growing_residual_preserves_original (t L r : Nat)
    (history : RefinedGrowingResidual t L r) :
    OneGrowingResidual t L r := by
  obtain ⟨e,K,he,hKL,hK,hcases⟩ := history
  exact ⟨e,K,he,hKL,hK,hcases.1⟩

/-- Both surviving original bits are forced to one on the same actual row. -/
theorem actual_twelve_eighteen_earlier_or_refined_growing
    (t L r c : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hr : r < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r+9*c]) :
    EarlierFourteen t L ∨ (r = 1 ∧ c = 1 ∧ RefinedGrowingResidual t L r) := by
  rcases actual_twelve_eighteen_earlier_or_one_growing t L r c d hL hr hc hd hp
    with hreturn | ⟨hc1,hg⟩
  · exact Or.inl hreturn
  · have href := refine_growing_residual t L r hg
    have hr1 : r = 1 := by
      obtain ⟨e,K,_he,_hKL,_hK,hcases⟩ := href
      exact hcases.2.1
    exact Or.inr ⟨hr1,hc1,href⟩

/-- The whole r=0 family now has the smaller actual Fourteen return. -/
theorem actual_twelve_eighteen_rzero_earlier_fourteen
    (t L c : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,2+9*c]) :
    EarlierFourteen t L := by
  have hp0 : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*0+9*c] := by
    simpa only [Nat.mul_zero,Nat.add_zero] using hp
  rcases actual_twelve_eighteen_earlier_or_refined_growing
    t L 0 c d hL (by decide) hc hd hp0 with hreturn | ⟨hbad,_rest⟩
  · exact hreturn
  · omega

def SixteenResidual (t L : Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-4)) e K ∧ K+2 = L ∧ 6 ≤ K ∧
    t-4 < t ∧ K < L ∧
    ∃ a b z n, SevenElevenTwelveGrowingPorts (columnSum e K) K a b z n

/-- Project the same two earlier ancestors, preserving their actual time and width. -/
theorem refined_growing_residual_sixteen (t L r : Nat)
    (history : RefinedGrowingResidual t L r) : SixteenResidual t L := by
  obtain ⟨d,J,hd,hJL,hJ,hcases⟩ := history
  have htpos := Actual196FourteenSourceNineReturnSlice.actual_width_four_positive
    (t-2) J d hJ hd
  obtain ⟨_n,_original_ports,hancestry⟩ := hcases.2.2.2
  obtain ⟨_hp,hJ7,e,H,_he,hHJ,_hw,_hcols,_ho,_hno,_heprefix,
    f,K,hf,hKH,_hw2,_hcols2,a,b,z,n,hports⟩ := hancestry
  have htime : ((t-2)-1)-1 = t-4 := by omega
  have hf' : Canonical (orbit 196 (t-4)) f K := by
    simpa only [htime] using hf
  exact ⟨f,K,hf',by omega,by omega,by omega,by omega,a,b,z,n,hports⟩

/-- The only residual starts with [12,18,18,13] and carries a genuine Sixteen ancestor. -/
theorem actual_twelve_eighteen_earlier_or_terminal_sixteen
    (t L r c : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hr : r < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r+9*c]) :
    EarlierFourteen t L ∨
      (r = 1 ∧ c = 1 ∧ RefinedGrowingResidual t L r ∧ SixteenResidual t L) := by
  rcases actual_twelve_eighteen_earlier_or_refined_growing
    t L r c d hL hr hc hd hp with hreturn | ⟨hr1,hc1,href⟩
  · exact Or.inl hreturn
  · exact Or.inr ⟨hr1,hc1,href,refined_growing_residual_sixteen t L r href⟩

#print axioms refine_growing_residual
#print axioms refined_growing_residual_preserves_original
#print axioms actual_twelve_eighteen_earlier_or_refined_growing
#print axioms actual_twelve_eighteen_rzero_earlier_fourteen
#print axioms refined_growing_residual_sixteen
#print axioms actual_twelve_eighteen_earlier_or_terminal_sixteen

end Actual196FourteenSourceEighteenTerminalReturn
