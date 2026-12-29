import P196.Actual196NongrowthAdjacency.NineSeventeenElevenIncoming
import P196.Actual196OneGrowthFirstHitSeventeenHighFirstPort

/-! SOURCE_ONLY_UNCOMPILED. The91711 parent remains pending; the CP162 low-source exclusion is accepted.
Every field of the917116 SAME growing predecessor is retained literally.
Only its existing high first bit is selected using the already accepted CP16218,8 low exclusion.
No actual occurrence, whole91711 exclusion, or closed return is asserted. -/
namespace P196.Actual196NongrowthAdjacency.NineSeventeenElevenHighSelection
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open SevenColumn (OverflowTail)
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false

theorem actual196_nine_seventeen_eleven_six_high_selection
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
      wordPrefix (columnSum e K) 4=[18,17,3+9*b,3+9*c] := by
  obtain ⟨e,K,p,b,c,can,ad,width,room,hp,hb,hc,nwidth,join,grows,word,
    low1,low2,low3,low4,high1,high2,high3,tail,middle,center⟩ :=
    NineSeventeenElevenIncoming.actual196_nine_seventeen_eleven_six_growing_history
      k W d hW hcanon hprefix
  have selected : p=1 := by
    apply Classical.byContradiction
    intro notOne
    have zero : p=0 := by omega
    have head := congrArg (fun xs : List Nat => xs.getD 0 0) word
    have second := congrArg (fun xs : List Nat => xs.getD 1 0) word
    have third := congrArg (fun xs : List Nat => xs.getD 2 0) word
    change columnSum e K 0=18 at head
    change columnSum e K 1=8+9*p at second
    change columnSum e K 2=3+9*b at third
    rw [zero] at second
    change columnSum e K 1=8 at second
    exact Actual196OneGrowthFirstHitSeventeenHighFirstPort.actual_eighteen_eight_low_impossible
      (k-1) K (3+9*b) e (by omega) (by omega) can head second third
  have highWord : wordPrefix (columnSum e K) 4=[18,17,3+9*b,3+9*c] := by
    simpa only [selected,Nat.reduceMul,Nat.reduceAdd] using word
  exact ⟨e,K,p,b,c,can,ad,width,room,hp,hb,hc,nwidth,join,grows,word,
    low1,low2,low3,low4,high1,high2,high3,tail,middle,center,selected,highWord⟩

end P196.Actual196NongrowthAdjacency.NineSeventeenElevenHighSelection

#print axioms P196.Actual196NongrowthAdjacency.NineSeventeenElevenHighSelection.actual196_nine_seventeen_eleven_six_high_selection
