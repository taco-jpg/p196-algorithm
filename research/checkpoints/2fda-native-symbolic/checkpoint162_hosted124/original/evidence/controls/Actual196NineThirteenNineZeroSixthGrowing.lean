import P196.Actual196TwoEightSevenTwoThreeElevenObstruction

/-!
The complete original zero-sixth predecessor tuple is retained.
Its nongrowing arm is now excluded by the two actual C obstructions.
The SAME predecessor witnesses gain their genuine growing mode;
the earlier outer a=1 and alternate-P branches are not altered here.
-/
namespace Actual196NineThirteenNineZeroSixthGrowing

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighSixthEarlier
open Actual196FourSixteenFourteenNineHighSixthEarlier
open Actual196NineThirteenNineZeroSixthEarlier
open Actual196TwoEightSevenTwoThreeElevenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def NineThirteenNineZeroSixthGrowingHistory
    (t L v s : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
      (wordPrefix (columnSum e K) 5=[4,16,14,4,7] ∨
       wordPrefix (columnSum e K) 5=[4,16,14,9,6])) ∨
     (K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      s=0 ∧ NineThirteenNineGrowingFrame K v (columnSum e K))) ∧
    (s=1 → K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 5=[4,16,14,9,6]) ∧
    (s=1 →
      wordPrefix (columnSum e K) 6=[4,16,14,9,6,17+v] ∧
      DecimalDigits.carry (columnSum e K) 6=1 ∧
      DecimalDigits.carry (columnSum e K) (K-5)=1 ∧
      DecimalDigits.carry (columnSum e K) (K-6)+v=1 ∧
      FourSixteenNineHighSixthEarlierHistory (t-1) K v e) ∧
    (s=0 → DecimalDigits.carry (columnSum e K) K=0 →
      (wordPrefix (columnSum e K) 6=[4,16,14,4,7,3] ∨
       wordPrefix (columnSum e K) 6=[4,16,14,9,6,13]) ∧
      FourSixteenFourteenZeroSixthEarlierHistory (t-1) K e)
    ∧ s=0 ∧ K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      NineThirteenNineGrowingFrame K v (columnSum e K)

theorem refine_nine_thirteen_nine_zero_sixth_growing
    (t L v s : Nat) (x : Nat → Nat)
    (hs0 : s=0)
    (old : NineThirteenNineZeroSixthEarlierHistory t L v s x) :
    NineThirteenNineZeroSixthGrowingHistory t L v s x := by
  obtain ⟨e,K,he,hK,ht,hwidth,hcols,hcases,hsone,hsdata,hzero⟩ := old
  have hg : K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      s=0 ∧ NineThirteenNineGrowingFrame K v (columnSum e K) := by
    rcases hcases with hng | hg
    · obtain ⟨_hp,history⟩ := hzero hs0 hng.2.1
      exact False.elim (four_sixteen_fourteen_zero_sixth_history_impossible
        (t-1) K e history)
    · exact hg
  exact ⟨e,K,he,hK,ht,hwidth,hcols,hcases,hsone,hsdata,hzero,
    hs0,hg.1,hg.2.1,hg.2.2.2⟩

theorem nine_thirteen_nine_zero_sixth_growing_preserves
    (t L v s : Nat) (x : Nat → Nat)
    (old : NineThirteenNineZeroSixthGrowingHistory t L v s x) :
    NineThirteenNineZeroSixthEarlierHistory t L v s x := by
  obtain ⟨e,K,he,hK,ht,hwidth,hcols,hcases,hsone,hsdata,hzero,
    _hs0,_hKL,_hg,_hframe⟩ := old
  exact ⟨e,K,he,hK,ht,hwidth,hcols,hcases,hsone,hsdata,hzero⟩

theorem actual_nine_thirteen_nine_zero_sixth_growing_predecessor
    (t L v : Nat) (x : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) 6=[9,13,9,9,14,6+v]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧
      K+1=L ∧ nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum x L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      NineThirteenNineGrowingFrame K v (columnSum e K) := by
  have hp' : wordPrefix (columnSum x L) 6=[9,13,9,9,14,6+v+9*0] := hp
  have old := actual_nine_thirteen_nine_zero_sixth_earlier
    t L v 0 x hL hv (by decide) hx hp'
  have current := refine_nine_thirteen_nine_zero_sixth_growing t L v 0 x rfl old
  obtain ⟨e,K,he,hK,ht,hwidth,hcols,_hcases,_hsone,_hsdata,_hzero,
    _hs0,hKL,hg,hframe⟩ := current
  exact ⟨e,K,he,hK,ht,hKL,hwidth,hcols,hg,hframe⟩

#print axioms refine_nine_thirteen_nine_zero_sixth_growing
#print axioms nine_thirteen_nine_zero_sixth_growing_preserves
#print axioms actual_nine_thirteen_nine_zero_sixth_growing_predecessor

end Actual196NineThirteenNineZeroSixthGrowing
