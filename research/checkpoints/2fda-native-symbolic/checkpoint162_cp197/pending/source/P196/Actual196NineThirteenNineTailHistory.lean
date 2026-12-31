import P196.Actual196NineThirteenNineHighSixthEarlier
import P196.Actual196FourSixteenNineTailHistory

/-!
The entire old incoming record remains inside its same e,K witnesses.
Only its existing s=1 branch gains the appended D -> E -> F -> H history.
Both original incoming modes and every s=0 alternative are retained.
This module is composition only.
-/
namespace Actual196NineThirteenNineTailHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighBit
open Actual196FourSixteenFourteenNineHighSixthEarlier
open Actual196NineThirteenNineHighSixthEarlier
open Actual196FourSixteenNineTailHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def NineThirteenNineTailHistory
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
    (s=1 → FourSixteenNineTailHistory (t-1) K v e)

theorem refine_nine_thirteen_nine_tail
    (t L v s : Nat) (d : Nat → Nat)
    (old : NineThirteenNineHighSixthEarlierHistory t L v s d) :
    NineThirteenNineTailHistory t L v s d := by
  obtain ⟨e,K,he,hK,ht,hwidth,hcols,hmodes,hhigh,hports⟩ := old
  refine ⟨e,K,he,hK,ht,hwidth,hcols,hmodes,hhigh,hports,?_⟩
  intro hs1
  exact refine_four_sixteen_nine_tail (t-1) K v e (hports hs1).2.2.2.2

theorem nine_thirteen_nine_tail_preserves
    (t L v s : Nat) (d : Nat → Nat)
    (h : NineThirteenNineTailHistory t L v s d) :
    NineThirteenNineHighSixthEarlierHistory t L v s d := by
  obtain ⟨e,K,he,hK,ht,hwidth,hcols,hmodes,hhigh,hports,_tail⟩ := h
  exact ⟨e,K,he,hK,ht,hwidth,hcols,hmodes,hhigh,hports⟩

theorem actual_nine_thirteen_nine_tail
    (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hs : s<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s]) :
    NineThirteenNineTailHistory t L v s d :=
  refine_nine_thirteen_nine_tail t L v s d
    (actual_nine_thirteen_nine_high_sixth_earlier t L v s d hL hv hs hd hp)

#print axioms refine_nine_thirteen_nine_tail
#print axioms nine_thirteen_nine_tail_preserves
#print axioms actual_nine_thirteen_nine_tail

end Actual196NineThirteenNineTailHistory
