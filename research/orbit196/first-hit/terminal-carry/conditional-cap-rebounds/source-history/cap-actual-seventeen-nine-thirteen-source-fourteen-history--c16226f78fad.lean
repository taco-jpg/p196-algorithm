import P196.CapActualEightNineSixteenSeventeenObstruction
import P196.CapActualSeventeenNineThirteenUpperSourceObstruction

/-!
Append the source-fourteen ancestry to the SAME selected growing witness
when its first source bit is one. The complete old histories, nongrowing
alternative, first-bit-zero alternative and both final bits remain.
-/
namespace CapActualSeventeenNineThirteenSourceFourteenHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open CapActualFifteenEightFourteenAncestorModes
open CapActualFourFourTwoFiveThirdEleven
open CapActualEightEightSelectedGrowingCorrelation
open CapActualSeventeenNineThirteenUpperSourceObstruction
open CapActualEightNineSixteenSeventeenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def EightEightSourceFourteenHistory
    (t L U : Nat) (d : Nat → Nat) : Prop :=
  EightEightUpperSourceOrderedHistory t L U d ∧
  0<t ∧ ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      (columnSum e K) 0=17 ∧
      OverflowTail [8,4,11,U] (segment (columnSum e K) 1 4) 17 1 1 ∧
      U=7 ∧ 5≤K ∧
      ∃ a b c d r, a<2 ∧ b<2 ∧ c<2 ∧ d<2 ∧ r<2 ∧
        a≤b ∧ a≤c ∧ d≤c ∧ d≤r ∧
        wordPrefix (columnSum e K) 5=[17,9*a,4+9*b,7+9*c,9*d] ∧
        SevenColumn.carry (9*d) r=d ∧
        (a=1 → SeventeenNineThirteenSourceFourteenHistory (t-1) K d e)) ∨
     (K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
      ∃ V, 10≤V ∧ wordPrefix (columnSum e K) 5=[4,4,2,5,V] ∧
        FourFourThirdElevenHistory (t-1) K V e))

theorem refine_eight_eight_source_fourteen
    (t L U : Nat) (d : Nat → Nat)
    (old : EightEightUpperSourceOrderedHistory t L U d) :
    EightEightSourceFourteenHistory t L U d := by
  obtain ⟨ht,e,K,he,hage,hw,hcols,hmodes⟩ := old.2
  refine ⟨old,ht,e,K,he,hage,hw,hcols,?_⟩
  rcases hmodes with
    ⟨hKL,hmode,hhead,htail,hU7,hK,a,b,c,f,r,
      ha,hb,hc,hf,hr,hab,hac,hfc,hfr,hsource,hlast⟩ | hng
  · have hfourteen : a=1 →
        SeventeenNineThirteenSourceFourteenHistory (t-1) K f e := by
      intro ha1
      have hb1 : b=1 := by omega
      have hc1 : c=1 := by omega
      have hselected : wordPrefix (columnSum e K) 5=[17,9,13,16,9*f] := by
        simpa only [ha1,hb1,hc1,Nat.mul_one,Nat.reduceAdd] using hsource
      exact actual_seventeen_nine_thirteen_source_fourteen
        (t-1) K f e hK hf he hselected
    exact Or.inl ⟨hKL,hmode,hhead,htail,hU7,hK,a,b,c,f,r,
      ha,hb,hc,hf,hr,hab,hac,hfc,hfr,hsource,hlast,hfourteen⟩
  · exact Or.inr hng

def FifteenEightSourceFourteenHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  FifteenEightUpperSourceOrderedHistory t L d ∧
  Canonical (orbit 196 t) d L ∧ 9≤L ∧
  wordPrefix (columnSum d L) 5=[15,8,14,4,9] ∧ 0<t ∧
  ∃ e K f J g M V c U,
    Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧ 0<t-1 ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
    (V=4 ∨ V=9) ∧ wordPrefix (columnSum e K) 5=[7,14,6,12,V] ∧
    Canonical (orbit 196 ((t-1)-1)) f J ∧ (t-1)-1<t-1 ∧ 0<(t-1)-1 ∧
    nextWidth (columnSum f J) J=K ∧
    (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
    J+1=K ∧ DecimalDigits.carry (columnSum f J) J=1 ∧ c<2 ∧
    wordPrefix (columnSum f J) 5=[16,16,9,2,V-2+9*c] ∧
    Canonical (orbit 196 (((t-1)-1)-1)) g M ∧ ((t-1)-1)-1<(t-1)-1 ∧
    nextWidth (columnSum g M) M=J ∧
    (∀ i, i<J → nextColumns (columnSum g M) M i=columnSum f J i) ∧
    M=J ∧ DecimalDigits.carry (columnSum g M) M=0 ∧
    (U=0 ∨ U=3 ∨ U=5 ∨ U=7) ∧
    wordPrefix (columnSum g M) 5=[8,8,4,11,U] ∧
    EightEightSourceFourteenHistory (((t-1)-1)-1) M U g ∧
    (U=7 → V=9 ∧ c=1)

theorem refine_fifteen_eight_source_fourteen
    (t L : Nat) (d : Nat → Nat)
    (old : FifteenEightUpperSourceOrderedHistory t L d) :
    FifteenEightSourceFourteenHistory t L d := by
  have hcopy : FifteenEightUpperSourceOrderedHistory t L d := old
  obtain ⟨_earlier,hd,hL9,hp,ht,e,K,f,J,g,M,V,c,U,
    he,hage1,ht1,hw1,hcols1,hKL,hmode1,hV,hpe,
    hf,hage2,ht2,hw2,hcols2,hJK,hmode2,hc,hpf,
    hg,hage3,hw3,hcols3,hMJ,hmode3,hU,hpg,hnext,hcorrelation⟩ := hcopy
  have hnew := refine_eight_eight_source_fourteen
    (((t-1)-1)-1) M U g hnext
  exact ⟨old,hd,hL9,hp,ht,e,K,f,J,g,M,V,c,U,
    he,hage1,ht1,hw1,hcols1,hKL,hmode1,hV,hpe,
    hf,hage2,ht2,hw2,hcols2,hJK,hmode2,hc,hpf,
    hg,hage3,hw3,hcols3,hMJ,hmode3,hU,hpg,hnew,hcorrelation⟩

theorem actual_six_fourteen_thirteen_source_fourteen
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,14,13,9,14]) :
    0<t ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 5=[15,8,14,4,9] ∧
      OverflowTail [14,13,9,14] (segment (columnSum e K) 1 4) 15 1 1 ∧
      FifteenEightSourceFourteenHistory (t-1) K e := by
  obtain ⟨ht,e,K,he,hage,hw,hcols,hKL,hmode,hprefix,htail,hold⟩ :=
    actual_six_fourteen_thirteen_upper_source_ordered t L d hL hd hp
  have hnew := refine_fifteen_eight_source_fourteen (t-1) K e hold
  exact ⟨ht,e,K,he,hage,hw,hcols,hKL,hmode,hprefix,htail,hnew⟩

end CapActualSeventeenNineThirteenSourceFourteenHistory

#print axioms CapActualSeventeenNineThirteenSourceFourteenHistory.refine_eight_eight_source_fourteen
#print axioms CapActualSeventeenNineThirteenSourceFourteenHistory.refine_fifteen_eight_source_fourteen
#print axioms CapActualSeventeenNineThirteenSourceFourteenHistory.actual_six_fourteen_thirteen_source_fourteen
