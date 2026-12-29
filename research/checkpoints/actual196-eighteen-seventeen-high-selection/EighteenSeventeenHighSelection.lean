import P196.Actual196NongrowthAdjacency.EighteenSeventeenBZeroExclusion
import P196.Actual196NongrowthAdjacency.NineSeventeenElevenHighSelection

/-! SOURCE_ONLY_UNCOMPILED. Same-witness consumers of pending b=0 exclusion.
Both original full existential types remain literal prefixes.
No occurrence or closed recurrence is asserted. -/
namespace P196.Actual196NongrowthAdjacency.EighteenSeventeenHighSelection
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false

theorem actual_eighteen_seventeen_high_selected
    (k W b c : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hb : b<2) (hc : c<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[18,17,3+9*b,3+9*c]) :
    ∃ e K, SameNongrowingFourStep k W d e K
      [18,17,3+9*b,3+9*c] [9,8,11+5*b,11-10*b+4*c] ∧
      6≤W ∧ W≠7 ∧ (W=6 → b=0 ∧ c=0) ∧ b=1 ∧ 8≤W ∧
      wordPrefix (columnSum e K) 4=[9,8,16,1+4*c] := by
  obtain ⟨e,K,step,room,notSeven,small⟩ :=
    EighteenSeventeenIncoming.actual_eighteen_seventeen_incoming
      k W b c d hW hb hc hcanon hprefix
  have selected : b=1 := by
    have bits : b=0 ∨ b=1 := by omega
    rcases bits with zero | one
    · have forbidden := hprefix
      rw [zero] at forbidden
      change wordPrefix (columnSum d W) 4=[18,17,3,3+9*c] at forbidden
      exact False.elim (EighteenSeventeenBZeroExclusion.actual_eighteen_seventeen_three_impossible
        k W c d hW hc hcanon forbidden)
    · exact one
  have notSix : W≠6 := by
    intro six
    have forced := small six
    omega
  have wide : 8≤W := by omega
  have word := step.2.2.2.2.2.2.1
  have selectedWord : wordPrefix (columnSum e K) 4=[9,8,16,1+4*c] := by
    simpa only [selected,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub] using word
  exact ⟨e,K,step,room,notSeven,small,selected,wide,selectedWord⟩

theorem actual_nine_seventeen_eleven_six_high_selected_history
    (k W : Nat) (d : Nat → Nat) (hW : 7≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[9,17,11,6]) :
    ∃ (e : Nat → Nat) (K p b c : Nat),
      Canonical (orbit 196 (k-1)) e K ∧ Admissible K (columnSum e K) ∧
      K+1=W ∧ 6≤K ∧ p<2 ∧ b<2 ∧ c<2 ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[18,8+9*p,3+9*b,3+9*c] ∧
      DecimalDigits.carry (columnSum e K) 1=1 ∧
      DecimalDigits.carry (columnSum e K) 2=p ∧
      DecimalDigits.carry (columnSum e K) 3=b ∧
      DecimalDigits.carry (columnSum e K) 4=c ∧
      DecimalDigits.carry (columnSum e K) (K-1)=p ∧
      DecimalDigits.carry (columnSum e K) (K-2)=b ∧
      DecimalDigits.carry (columnSum e K) (K-3)=c ∧
      OverflowTail [17,11,6] (segment (columnSum e K) 1 3) 18 1 1 ∧
      (K=6 → b=c) ∧ (K=7 → c=1) ∧ p=1 ∧
      wordPrefix (columnSum e K) 4=[18,17,3+9*b,3+9*c] ∧ b=1 ∧ 8≤K ∧ 9≤W ∧
      ∃ f J, SameNongrowingFourStep (k-1) K e f J
        [18,17,3+9*b,3+9*c] [9,8,11+5*b,11-10*b+4*c] := by
  obtain ⟨e,K,p,b,c,can,ad,width,room,hp,hb,hc,nwidth,join,grows,word,
    low1,low2,low3,low4,high1,high2,high3,tail,middle,center,pOne,highWord⟩ :=
    NineSeventeenElevenHighSelection.actual196_nine_seventeen_eleven_six_high_selection
      k W d hW hcanon hprefix
  obtain ⟨f,J,step,_six,_notSeven,_small,bOne,wide,_selectedWord⟩ :=
    actual_eighteen_seventeen_high_selected
      (k-1) K b c e (by omega) hb hc can highWord
  exact ⟨e,K,p,b,c,can,ad,width,room,hp,hb,hc,nwidth,join,grows,word,
    low1,low2,low3,low4,high1,high2,high3,tail,middle,center,pOne,highWord,
    bOne,wide,by omega,f,J,step⟩

end P196.Actual196NongrowthAdjacency.EighteenSeventeenHighSelection

#print axioms P196.Actual196NongrowthAdjacency.EighteenSeventeenHighSelection.actual_eighteen_seventeen_high_selected
#print axioms P196.Actual196NongrowthAdjacency.EighteenSeventeenHighSelection.actual_nine_seventeen_eleven_six_high_selected_history
