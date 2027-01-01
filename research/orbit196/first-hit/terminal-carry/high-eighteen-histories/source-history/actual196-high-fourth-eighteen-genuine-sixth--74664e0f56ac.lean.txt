import P196.Actual196HighFourthEighteenSharp

/-!
The next emission of the SAME genuine growing source sharpens the H=18
five-map restriction. It forces the existing [5,14,9,9] ancestor's next
pair to (13,12), and its genuine source has fifth/sixth values in
{4,13} x {8,17}. The next lower/reflected ports also agree.
All prior records, full maps, modes, widths and strict ages are retained.
-/
namespace Actual196HighFourthEighteenGenuineSixth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FifteenZeroSevenHighFourthUpperFifthAncestry
open Actual196OneEightFourteenFourteenFifthBound
open Actual196HighFourthUpperFifthTailRestriction
open Actual196HighFourthUpperFifthGrowingTail
open Actual196FiveFourteenGrowingFifthPorts
open Actual196HighFourthUpperFifthGrowingFifthPorts
open Actual196HighFourthEighteenSharp

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem eighteen_prefix_width_eight
    (L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hp : wordPrefix (columnSum d L) 6=[16,12,0,7,9,18]) :
    8≤L := by
  by_cases h8 : 8≤L
  · exact h8
  · have h7 : L=7 := by omega
    have h1 : columnSum d L 1=12 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) hp
    have h5 : columnSum d L 5=18 :=
      congrArg (fun xs : List Nat => xs.getD 5 0) hp
    subst L
    have hs := columnSum_symmetric d 7 1 (by decide)
    change columnSum d 7 1=columnSum d 7 5 at hs
    omega

private theorem eighteen_genuine_sixth_balance
    (A B C D p r s : Nat)
    (hD : D<19) (hr : r<2) (hs : s<2)
    (hcases : (A=13 ∧ (B=12 ∨ B=17)) ∨
      (A=18 ∧ (B=2 ∨ B=7)))
    (hports : (p=0 ∧ C=4 ∧ A=13) ∨
      (p=1 ∧ (C=13 ∨ C=18) ∧ A=C))
    (hreverse : SevenColumn.carry D s=r)
    (hemit : B=SevenColumn.lowDigit D p+SevenColumn.lowDigit C r) :
    A=13 ∧ B=12 ∧
    ((p=0 ∧ C=4) ∨ (p=1 ∧ C=13)) ∧
    D=8+9*r ∧ SevenColumn.carry D p=r := by
  have hr01 : r=0 ∨ r=1 := by omega
  have hlow : SevenColumn.lowDigit D p<10 := by
    unfold SevenColumn.lowDigit
    exact Nat.mod_lt _ (by decide)
  have hkept : A=13 ∧ B=12 ∧
      ((p=0 ∧ C=4) ∨ (p=1 ∧ C=13)) := by
    rcases hports with ⟨rfl,rfl,rfl⟩ | ⟨rfl,hC,hA⟩
    · have hsmall : SevenColumn.lowDigit 4 r≤5 := by
        rcases hr01 with rfl | rfl <;> decide
      rcases hcases with ⟨_,hB⟩ | ⟨hbad,_⟩
      · have hB12 : B=12 := by
          rcases hB with h12 | h17
          · exact h12
          · omega
        exact ⟨rfl,hB12,Or.inl ⟨rfl,rfl⟩⟩
      · omega
    · rcases hC with rfl | rfl
      · have hsmall : SevenColumn.lowDigit 13 r≤4 := by
          rcases hr01 with rfl | rfl <;> decide
        have hB12 : B=12 := by
          rcases hcases with ⟨_,hB⟩ | ⟨hbad,_⟩
          · rcases hB with h12 | h17
            · exact h12
            · omega
          · omega
        exact ⟨hA,hB12,Or.inr ⟨rfl,rfl⟩⟩
      · have hlarge : 8≤SevenColumn.lowDigit 18 r := by
          rcases hr01 with rfl | rfl <;> decide
        exfalso
        rcases hcases with ⟨hbad,_⟩ | ⟨_,hB⟩
        · omega
        · rcases hB with h2 | h7 <;> omega
  have hp : p<2 := by
    rcases hkept.2.2 with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have hC : C=4+9*p := by
    rcases hkept.2.2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  have hy : SevenColumn.carry (4+9*p) r=p := by
    rcases hkept.2.2 with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      rcases hr01 with rfl | rfl <;> rfl
  have hv : 4+8=SevenColumn.lowDigit D p+
      SevenColumn.lowDigit (4+9*p) r := by
    simpa only [hkept.2.1,hC] using hemit
  have hbalance :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      4 8 p D r s (by decide) (by decide) hp hD hr hs hy hv hreverse
  exact ⟨hkept.1,hkept.2.1,hkept.2.2,hbalance.1,hbalance.2⟩

theorem same_chain_eighteen_genuine_sixth
    (t L K : Nat) (d a b c e f : Nat → Nat)
    (hL : 7≤L)
    (hp : wordPrefix (columnSum d L) 6=[16,12,0,7,9,18])
    (ha : SameNongrowingFourStep t L d a L [16,12,0,7] [8,6,0,3])
    (hb : SameNongrowingFourStep (t-1) L a b L [8,6,0,3] [4,3,0,1])
    (hc : SameNongrowingFourStep (t-1-1) L b c L [4,3,0,1] [2,1,10,0])
    (he : Canonical (orbit 196 (t-1-1-1-1)) e K)
    (hKL : K+1=L)
    (hmap : ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum c L i)
    (hgrow : DecimalDigits.carry (columnSum e K) K=1)
    (hep : wordPrefix (columnSum e K) 4=[11,9,0,0])
    (hf : SameNongrowingFourStep (t-1-1-1-1) K e f K [11,9,0,0] [5,14,9,9])
    (q : Nat → Nat) (J : Nat)
    (hq : Canonical (orbit 196 (t-1-1-1-1-1-1)) q J)
    (hqw : nextWidth (columnSum q J) J=K)
    (hqmap : ∀ i, i<K → nextColumns (columnSum q J) J i=columnSum f K i)
    (hqgrow : DecimalDigits.carry (columnSum q J) J=1) :
    columnSum f K 4=13 ∧ columnSum f K 5=12 ∧
    6≤J ∧ J+1=K ∧
    wordPrefix (columnSum q J) 6=
      [14,18,0,18,columnSum q J 4,columnSum q J 5] ∧
    ((DecimalDigits.carry (columnSum q J) (J-4)=0 ∧ columnSum q J 4=4) ∨
     (DecimalDigits.carry (columnSum q J) (J-4)=1 ∧ columnSum q J 4=13)) ∧
    (columnSum q J 5=8 ∨ columnSum q J 5=17) ∧
    columnSum q J 5=8+9*DecimalDigits.carry (columnSum q J) (J-5) ∧
    DecimalDigits.carry (columnSum q J) 6=
      DecimalDigits.carry (columnSum q J) (J-5) := by
  obtain ⟨hsharp,_hJ5,hJK,hprefix,hmatching,hports⟩ :=
    same_chain_eighteen_genuine_sharp t L K d a b c e f
      hL hp ha hb hc he hKL hmap hgrow hep hf q J hq hqw hqmap hqgrow
  have hL8 := eighteen_prefix_width_eight L d hL hp
  have hJ6 : 6≤J := by omega
  let Q := columnSum q J
  have hqa : Admissible J Q := canonical_admissible _ _ _ hq
  have hQg : DecimalDigits.carry Q J=1 := hqgrow
  have hQ0 : Q 0=14 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
  have hQ1 : Q 1=18 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
  have hQ2 : Q 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  have hQ3 : Q 3=18 := congrArg (fun xs : List Nat => xs.getD 3 0) hprefix
  have hD : Q 5<19 := by
    have hh := hqa.2.2.1 5 (by omega)
    omega
  have hr : DecimalDigits.carry Q (J-5)<2 := by
    have hh := DecimalDigits.carry_bounded Q J hqa.2.2.1 (J-5) (by omega)
    omega
  have hs : DecimalDigits.carry Q (J-1-5)<2 := by
    have hh := DecimalDigits.carry_bounded Q J hqa.2.2.1 (J-1-5) (by omega)
    omega
  have href := (folded_carry_transition Q J 5 (by omega) hqa.2.2.2.1).2
  have hreverse : SevenColumn.carry (Q 5) (DecimalDigits.carry Q (J-1-5))=
      DecimalDigits.carry Q (J-5) := href.symm
  have hsym : Q (J-5)=Q 4 := by
    have hh := hqa.2.2.2.1 4 (by omega)
    have hi : J-1-4=J-5 := by omega
    simpa only [hi] using hh.symm
  have hmatched : DecimalDigits.carry Q 5=
      DecimalDigits.carry Q (J-4) := hmatching
  have hemit := folded_emission_overflow Q J 5 (by omega) hQg
  have hpoint : nextColumns Q J 5=columnSum f K 5 := hqmap 5 (by omega)
  have hout : columnSum f K 5=
      SevenColumn.lowDigit (Q 5) (DecimalDigits.carry Q (J-4))+
      SevenColumn.lowDigit (Q 4) (DecimalDigits.carry Q (J-5)) := by
    rw [hpoint] at hemit
    simpa only [extended,show 5<J from by omega,
      show J-5<J from by omega,if_true,output,hmatched,hsym,
      SevenColumn.lowDigit] using hemit
  have hselected := eighteen_genuine_sixth_balance
    (columnSum f K 4) (columnSum f K 5) (Q 4) (Q 5)
    (DecimalDigits.carry Q (J-4)) (DecimalDigits.carry Q (J-5))
    (DecimalDigits.carry Q (J-1-5)) hD hr hs hsharp hports hreverse hout
  have hDvalue : Q 5=8+9*DecimalDigits.carry Q (J-5) := hselected.2.2.2.1
  have hDcases : Q 5=8 ∨ Q 5=17 := by omega
  have hprefix6 : wordPrefix Q 6=[14,18,0,18,Q 4,Q 5] := by
    change [Q 0,Q 1,Q 2,Q 3,Q 4,Q 5]=[14,18,0,18,Q 4,Q 5]
    rw [hQ0,hQ1,hQ2,hQ3]
  have hnext : DecimalDigits.carry Q 6=
      DecimalDigits.carry Q (J-5) := by
    change SevenColumn.carry (Q 5) (DecimalDigits.carry Q 5)=_
    rw [hmatched]
    exact hselected.2.2.2.2
  exact ⟨hselected.1,hselected.2.1,hJ6,hJK,hprefix6,
    hselected.2.2.1,hDcases,hDvalue,hnext⟩

def SixteenTwelveEighteenGenuineSixthAncestors
    (t L H : Nat) (d : Nat → Nat) : Prop :=
  SixteenTwelveEighteenGuardedAncestors t L H d ∧
  SixteenTwelveHighSixthGrowingFifthPortAncestors t L H d ∧
  SixteenTwelveHighSixthGrowingTailAncestors t L H d ∧
  SixteenTwelveHighSixthActualAncestors t L H d ∧
  ∃ a b c e K f,
    SameNongrowingFourStep t L d a L [16,12,0,7] [8,6,0,3] ∧
    SameNongrowingFourStep (t-1) L a b L [8,6,0,3] [4,3,0,1] ∧
    SameNongrowingFourStep (t-1-1) L b c L [4,3,0,1] [2,1,10,0] ∧
    Canonical (orbit 196 (t-1-1-1-1)) e K ∧ 5≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum c L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 4=[11,9,0,0] ∧
    OverflowTail [1,10,0] (segment (columnSum e K) 1 3) 11 1 1 ∧
    SameNongrowingFourStep (t-1-1-1-1) K e f K [11,9,0,0] [5,14,9,9] ∧
    FiveFourteenIncomingHistory (t-1-1-1-1-1) K f ∧
    t-1<t ∧ t-1-1<t-1 ∧ t-1-1-1<t-1-1 ∧
    t-1-1-1-1<t-1-1-1 ∧ t-1-1-1-1-1<t-1-1-1-1 ∧
    7≤L ∧ 6≤K ∧ 13≤columnSum f K 4 ∧
    FiveFourteenUpperFifthTailIncomingHistory (t-1-1-1-1-1) K f ∧
    FiveFourteenGenuineGrowingTailHistory (t-1-1-1-1-1) K f ∧
    FiveFourteenGenuineGrowingFifthPortHistory (t-1-1-1-1-1) K f ∧
    (H=18 →
      (((columnSum f K 4=13 ∧ (columnSum f K 5=12 ∨ columnSum f K 5=17)) ∨
        (columnSum f K 4=18 ∧ (columnSum f K 5=2 ∨ columnSum f K 5=7))) ∧
       (∀ q J,
         Canonical (orbit 196 (t-1-1-1-1-1-1)) q J →
         nextWidth (columnSum q J) J=K →
         (∀ i, i<K → nextColumns (columnSum q J) J i=columnSum f K i) →
         DecimalDigits.carry (columnSum q J) J=1 →
         5≤J ∧ J+1=K ∧ wordPrefix (columnSum q J) 4=[14,18,0,18] ∧
         DecimalDigits.carry (columnSum q J) 5=
           DecimalDigits.carry (columnSum q J) (J-4) ∧
         ((DecimalDigits.carry (columnSum q J) (J-4)=0 ∧
             columnSum q J 4=4 ∧ columnSum f K 4=13) ∨
          (DecimalDigits.carry (columnSum q J) (J-4)=1 ∧
             (columnSum q J 4=13 ∨ columnSum q J 4=18) ∧
             columnSum f K 4=columnSum q J 4))))) ∧
    (H=18 → ∀ q J,
      Canonical (orbit 196 (t-1-1-1-1-1-1)) q J →
      nextWidth (columnSum q J) J=K →
      (∀ i, i<K → nextColumns (columnSum q J) J i=columnSum f K i) →
      DecimalDigits.carry (columnSum q J) J=1 →
      columnSum f K 4=13 ∧ columnSum f K 5=12 ∧
      6≤J ∧ J+1=K ∧
      wordPrefix (columnSum q J) 6=
        [14,18,0,18,columnSum q J 4,columnSum q J 5] ∧
      ((DecimalDigits.carry (columnSum q J) (J-4)=0 ∧ columnSum q J 4=4) ∨
       (DecimalDigits.carry (columnSum q J) (J-4)=1 ∧ columnSum q J 4=13)) ∧
      (columnSum q J 5=8 ∨ columnSum q J 5=17) ∧
      columnSum q J 5=8+9*DecimalDigits.carry (columnSum q J) (J-5) ∧
      DecimalDigits.carry (columnSum q J) 6=
        DecimalDigits.carry (columnSum q J) (J-5))

theorem refine_sixteen_twelve_eighteen_genuine_sixth
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveEighteenGuardedAncestors t L H d) :
    SixteenTwelveEighteenGenuineSixthAncestors t L H d := by
  have hcopy := old
  obtain ⟨previousPorts,previousGrowing,previous,a,b,c,e,K,f,ha,hb,hc,he,hK,hKL,hw,hmap,
    hgrow,hep,htail,hf,hprevious,hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,
    hftail,hgenuine,hports,hguard⟩ := hcopy
  have hp : wordPrefix (columnSum d L) 6=[16,12,0,7,9,H] := previous.2.2.1
  refine ⟨old,previousPorts,previousGrowing,previous,a,b,c,e,K,f,ha,hb,hc,he,hK,hKL,hw,hmap,
    hgrow,hep,htail,hf,hprevious,hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,
    hftail,hgenuine,hports,hguard,?_⟩
  intro hH18 q J hq hqw hqmap hqgrow
  rw [hH18] at hp
  exact same_chain_eighteen_genuine_sixth t L K d a b c e f
    hL7 hp ha hb hc he hKL hmap hgrow hep hf q J hq hqw hqmap hqgrow

def HighFourthEighteenGenuineSixthHistory
    (t L b p : Nat) (d : Nat → Nat) : Prop :=
  HighFourthEighteenGuardedHistory t L b p d ∧
  HighFourthUpperFifthGrowingFifthPortHistory t L b p d ∧
  HighFourthUpperFifthGrowingTailHistory t L b p d ∧
  HighFourthUpperFifthTailHistory t L b p d ∧
  ∃ u K e J F,
    Canonical (orbit 196 (t-1)) u K ∧
    Canonical (orbit 196 ((t-1)-1)) e J ∧
    9≤L ∧ K=L ∧ J+1=K ∧ 8≤J ∧
    nextWidth (columnSum u K) K=L ∧
    nextWidth (columnSum e J) J=K ∧
    (∀ i, i<L → nextColumns (columnSum u K) K i=columnSum d L i) ∧
    (∀ i, i<K → nextColumns (columnSum e J) J i=columnSum u K i) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    DecimalDigits.carry (columnSum e J) J=1 ∧
    wordPrefix (columnSum u K) 6=[7,10,3,7,17,F] ∧
    wordPrefix (columnSum e J) 6=[16,12,0,7,9,F+10] ∧
    ((p=0 ∧ F=3) ∨ (p=1 ∧ b=0 ∧ F=7) ∨ (p=1 ∧ b=1 ∧ F=8)) ∧
    t-1<t ∧ (t-1)-1<t-1 ∧
    SixteenTwelveZeroSevenActualAncestors ((t-1)-1) J e ∧
    SixteenTwelveHighSixthActualAncestors ((t-1)-1) J (F+10) e ∧
    SixteenTwelveHighSixthGrowingTailAncestors ((t-1)-1) J (F+10) e ∧
    SixteenTwelveHighSixthGrowingFifthPortAncestors ((t-1)-1) J (F+10) e ∧
    SixteenTwelveEighteenGuardedAncestors ((t-1)-1) J (F+10) e ∧
    SixteenTwelveEighteenGenuineSixthAncestors ((t-1)-1) J (F+10) e

theorem refine_high_fourth_eighteen_genuine_sixth
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthEighteenGuardedHistory t L b p d) :
    HighFourthEighteenGenuineSixthHistory t L b p d := by
  have hcopy := old
  obtain ⟨previousPorts,previousGrowing,previous,u,K,e,J,F,hu,he,hL9,hKL,hJK,hJ8,
    huw,hew,hum,hem,hun,heg,hup,hep,hcases,hage0,hage1,hprevious,hpreviousTail,
    hgenuine,hports,hguard⟩ := hcopy
  have hnew := refine_sixteen_twelve_eighteen_genuine_sixth ((t-1)-1) J (F+10) e hguard
  exact ⟨old,previousPorts,previousGrowing,previous,u,K,e,J,F,hu,he,hL9,hKL,hJK,hJ8,
    huw,hew,hum,hem,hun,heg,hup,hep,hcases,hage0,hage1,hprevious,hpreviousTail,
    hgenuine,hports,hguard,hnew⟩

theorem actual_fifteen_zero_seven_high_fourth_eighteen_genuine_sixth
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthEighteenGenuineSixthHistory t L b p d := by
  have old := actual_fifteen_zero_seven_high_fourth_eighteen_guarded
    t L b p d hL hb hpbit hd hp
  exact refine_high_fourth_eighteen_genuine_sixth t L b p d old

end Actual196HighFourthEighteenGenuineSixth

#print axioms Actual196HighFourthEighteenGenuineSixth.same_chain_eighteen_genuine_sixth
#print axioms Actual196HighFourthEighteenGenuineSixth.refine_sixteen_twelve_eighteen_genuine_sixth
#print axioms Actual196HighFourthEighteenGenuineSixth.refine_high_fourth_eighteen_genuine_sixth
#print axioms Actual196HighFourthEighteenGenuineSixth.actual_fifteen_zero_seven_high_fourth_eighteen_genuine_sixth
