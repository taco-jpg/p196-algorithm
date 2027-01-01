import P196.Actual196ElevenZeroTenNineObstruction
import P196.Actual196TwoTwoOneZeroTenIncomingHistory

/-! Retain the whole original incoming history and refine its SAME growing
predecessor. The nongrowing branch remains intact. No new FirstHit claim,
free word witness, terminal-port deletion or stronger public width is used. -/
namespace Actual196TwoTwoOneZeroTenPositiveGrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail)
open Actual196TwoTwoOneZeroTenIncomingHistory
open Actual196ElevenZeroTenNineObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def PositiveGrowingHistory (t L : Nat) (d : Nat → Nat) : Prop :=
  TwoTwoOneZeroTenHistory t L d ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 5=[1,1,0,10,4] ∧
      OneOneZeroTenFourHistory (t-1) K e) ∨
     (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      ∃ D, (D=0 ∨ D=10) ∧
        wordPrefix (columnSum e K) 5=[11,9,10,9,D] ∧
        OverflowTail [2,1,0,10] (segment (columnSum e K) 1 4) 11 1 1))

theorem refine_positive_growing_history
    (t L : Nat) (d : Nat → Nat) (old : TwoTwoOneZeroTenHistory t L d) :
    PositiveGrowingHistory t L d := by
  have hcopy := old
  obtain ⟨hd,hL,hp,_ht,e,K,he,hage,hw,hmap,hcases⟩ := hcopy
  have ha := canonical_admissible _ _ _ hd
  have h0 : columnSum d L 0=2 :=
    congrArg (fun s : List Nat => s.getD 0 0) hp
  have h4 : columnSum d L 4=10 :=
    congrArg (fun s : List Nat => s.getD 4 0) hp
  have hL6 : 6≤L := by
    by_cases hwide : 6≤L
    · exact hwide
    · have hL5 : L=5 := by omega
      have href := ha.2.2.2.1 0 (by omega)
      have hi : L-1-0=4 := by omega
      rw [hi,h0,h4] at href
      omega
  have hmax : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5≤K := by omega
  refine ⟨old,e,K,he,hage,hw,hmap,?_⟩
  rcases hcases with hflat | hgrow
  · exact Or.inl hflat
  · obtain ⟨hmode,hKL,a,D,ha2,hD,hprefix,htail⟩ := hgrow
    have ha1 : a=1 := by
      by_cases ha0 : a=0
      · have hz : wordPrefix (columnSum e K) 5=[11,0,10,9,D] := by
          simpa only [ha0,Nat.mul_zero] using hprefix
        rcases hD with hD0 | hD10
        · rw [hD0] at hz
          exact False.elim
            (actual_eleven_zero_ten_nine_zero_impossible (t-1) K e hK he hz)
        · rw [hD10] at hz
          exact False.elim
            (actual_eleven_zero_ten_nine_ten_impossible (t-1) K e hK he hz)
      · omega
    have hnew : wordPrefix (columnSum e K) 5=[11,9,10,9,D] := by
      simpa only [ha1,Nat.mul_one] using hprefix
    exact Or.inr ⟨hmode,hKL,D,hD,hnew,htail⟩

end Actual196TwoTwoOneZeroTenPositiveGrowingHistory

#print axioms Actual196TwoTwoOneZeroTenPositiveGrowingHistory.refine_positive_growing_history
