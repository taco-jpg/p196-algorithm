import P196.Direct196Overflow.BTwoOverflowActual
import P196.Direct196Overflow.BFifthActual
import P196.Direct196Overflow.ZeroGapBThirdActual

/-!
The late complete B branch has the exact three-step physical chain
excluded by BTwoOverflowActual. Every predecessor below is selected on
the same original ordinary196 clock. No first-hit or final palindrome
premise is needed for this complete-word exclusion.
-/
namespace Direct196Overflow.BFullExclusion

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection
open RegularInverse
open ZeroGapBFull (Edge)

set_option autoImplicit false
set_option Elab.async false

/-- The complete B state11 word has the existing fixed first three
coefficients. This reads its actual nonempty grammar run. -/
private theorem complete_middle_head (q : Nat → Nat) (m : Nat)
    (v : List Nat) (hm : 1 ≤ m) (hlen : v.length = m)
    (hrun : Run Edge ZeroGapBSecond.State.s11 v ZeroGapBSecond.State.s11)
    (hword : wordPrefix q (m + 4) = 2 :: 17 :: (v ++ [17,2])) :
    wordPrefix q 3 = [2,17,14] := by
  have hv : ∃ tail : List Nat, v = 14 :: tail := by
    cases v with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons a tail =>
        obtain ⟨z,he,_⟩ := hrun
        have ha : a = 14 := by
          simp only [Edge, ZeroGapBSecond.edges,
            List.mem_singleton, Prod.mk.injEq] at he
          exact he.1
        exact ⟨tail,by rw [ha]⟩
  obtain ⟨tail,hv⟩ := hv
  have hp := hword
  rw [hv] at hp
  have h0 : q 0 = 2 := by
    simpa using ZeroGapBWhole.prefix_value q (m + 4)
      (2 :: 17 :: ((14 :: tail) ++ [17,2])) hp 0 (by omega)
  have h1 : q 1 = 17 := by
    simpa using ZeroGapBWhole.prefix_value q (m + 4)
      (2 :: 17 :: ((14 :: tail) ++ [17,2])) hp 1 (by omega)
  have h2 : q 2 = 14 := by
    simpa using ZeroGapBWhole.prefix_value q (m + 4)
      (2 :: 17 :: ((14 :: tail) ++ [17,2])) hp 2 (by omega)
  change [q 0,q 1,q 2] = [2,17,14]
  rw [h0,h1,h2]

/-- An actual ordinary196 row at time at least105 cannot be the COMPLETE
B target of width m+4, m≥4. The shorter incoming row is forced to overflow
by the already proved late source guard at time t-5≥100. -/
theorem actual_full_B_impossible (t m : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d (m + 4))
    (hp : wordPrefix (columnSum d (m + 4)) (m + 4) = ZeroGapB.target m 11) :
    False := by
  obtain ⟨heven,f,v,hf,hcf,hlen,hrun,hword,hsym⟩ :=
    ZeroGapBFull.actual196_full_second_contract t m d (by omega) hcan hp
  have hfront := complete_middle_head (columnSum f (m + 4)) m v
    (by omega) hlen hrun hword
  obtain ⟨g,K,hg,hW,hcolsGF⟩ :=
    ZeroGapASecondActual.previous_columns (t - 2) (m + 4) f (by omega) hf
  rw [show (t - 2) - 1 = t - 3 by omega] at hg
  let qg := columnSum g K
  change nextWidth qg K = m + 4 at hW
  change ∀ i, i < m + 4 →
    nextColumns qg K i = columnSum f (m + 4) i at hcolsGF
  have hag : Admissible K qg := canonical_admissible _ _ _ hg
  have hfit : 3 ≤ nextWidth qg K := by omega
  have hproject := Agent124.PrefixK.projectK_congr 3
    (nextColumns qg K) (columnSum f (m + 4)) (m + 4) hcolsGF
  have hprefix : wordPrefix (nextColumns qg K) 3 =
      wordPrefix (columnSum f (m + 4)) 3 := by
    simpa only [Agent124.PrefixK.projectK_long 3 (nextColumns qg K)
      (m + 4) (by omega),
      Agent124.PrefixK.projectK_long 3 (columnSum f (m + 4))
        (m + 4) (by omega)] using hproject
  obtain ⟨hcg,hpg⟩ :=
    ZeroGapBThirdActual.actual_pair_image qg K hag hfit (hprefix.trans hfront)
  have hK : K = m + 4 := by simpa [nextWidth,hcg] using hW
  subst K
  change DecimalDigits.carry (columnSum g (m + 4)) (m + 4) = 0 at hcg
  change wordPrefix (columnSum g (m + 4)) 3 = [1,8,17] at hpg
  change ∀ i, i < m + 4 →
    nextColumns (columnSum g (m + 4)) (m + 4) i =
      columnSum f (m + 4) i at hcolsGF
  obtain ⟨e4,he4,hW4,hc4,hp4,hl4,hh4,hd4,hcols4⟩ :=
    BFourthActual.previous_one_eight_seventeen (t - 3) (m + 4) g
      (by omega) (by omega) hg hpg
  rw [show (t - 3) - 1 = t - 4 by omega] at he4
  obtain ⟨e5,he5,hW5,hc5,hp5,hfour,hcols5⟩ :=
    BFifthActual.late_previous_ten_seven_nine (t - 4) (m + 4 - 1) e4
      (by omega) (by omega) he4 hp4
  rw [show (t - 4) - 1 = t - 5 by omega] at he5
  let k := m / 2 + 1
  have hk : 3 ≤ k := by dsimp only [k]; omega
  have hwidth0 : (m + 4 - 1) - 1 = 2 * k := by dsimp only [k]; omega
  have hwidth1 : m + 4 - 1 = 2 * k + 1 := by dsimp only [k]; omega
  have hwidth2 : m + 4 = 2 * k + 2 := by dsimp only [k]; omega
  rw [hwidth0] at he5 hc5 hcols5
  rw [hwidth1] at he4 hc4 hcols4 hcols5
  rw [hwidth2] at hf hg hcg hcolsGF hword hcols4
  have hvlen : v.length = 2 * k - 2 := by omega
  have hvsym : ∀ i, i < v.length →
      v.getD i 0 = v.getD (v.length - 1 - i) 0 := by
    intro i hi
    simpa only [hlen] using hsym i (by omega)
  exact BTwoOverflowActual.actual_three_step_impossible k
    (columnSum e5 (2 * k)) (columnSum e4 (2 * k + 1))
    (columnSum g (2 * k + 2)) (columnSum f (2 * k + 2)) hk
    (canonical_admissible _ _ _ he5)
    (canonical_admissible _ _ _ he4)
    (canonical_admissible _ _ _ hg)
    hc5 hc4 hcg hcols5 hcols4 hcolsGF v hvlen hrun hword hvsym

#print axioms actual_full_B_impossible

end Direct196Overflow.BFullExclusion
