import P196.Actual196HighFourthThirteenSeventeenHistory
import P196.Actual196HighFourthEighteenNongrowingCut

/-!
The H=13/H=17 low-nine two-nongrowing incoming arm forces f4=18,
with f5=6 or f5=7 respectively. The SAME earlier rows are retained
as [2,17,9,9,8,13] and [1,8,9,9,14,6].
The head-one actual sixth bound and the two-map transport are reused
from the H18 nongrowing source with explicit credit; only the selected
H13/H17 tail implication is new. Both whole old records, the other
nongrowing arm, genuine growing mode and H=18 remain.
-/
namespace Actual196HighFourthLowerSixthNongrowingCut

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
open Actual196HighFourthSelectedGenuineFifth
open Actual196HighFourthThirteenSeventeenSharp
open Actual196HighFourthThirteenSeventeenHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem selected_lower_numeric_bounds
    (H A B : Nat) (h : SelectedLowerSixthPairs H A B) :
    (A=13 ∨ A=17 ∨ A=18) ∧ B≤17 ∧
    (A=18 → B=2 ∨ (H=13 ∧ B=6) ∨ (H=17 ∧ B=7)) := by
  unfold SelectedLowerSixthPairs at h
  rcases h with ⟨rfl,hpairs⟩ | ⟨rfl,hpairs⟩
  · rcases hpairs with ⟨rfl,hB⟩ | ⟨rfl,hB⟩ | ⟨rfl,hB⟩
    · refine ⟨Or.inl rfl,by omega,?_⟩
      intro hbad
      omega
    · refine ⟨Or.inr (Or.inl rfl),by omega,?_⟩
      intro hbad
      omega
    · refine ⟨Or.inr (Or.inr rfl),by omega,?_⟩
      intro _hA
      rcases hB with h2 | h6
      · exact Or.inl h2
      · exact Or.inr (Or.inl ⟨rfl,h6⟩)
  · rcases hpairs with ⟨rfl,hB⟩ | ⟨rfl,hB⟩ | ⟨rfl,hB⟩
    · refine ⟨Or.inl rfl,by omega,?_⟩
      intro hbad
      omega
    · refine ⟨Or.inr (Or.inl rfl),by omega,?_⟩
      intro hbad
      omega
    · refine ⟨Or.inr (Or.inr rfl),by omega,?_⟩
      intro _hA
      rcases hB with h2 | h7
      · exact Or.inl h2
      · exact Or.inr (Or.inr ⟨rfl,h7⟩)

private theorem lower_sixth_first_sources
    (A E R p u : Nat) (hA : A=13 ∨ A=17 ∨ A=18)
    (hE : E<19) (hR : R<19) (hp : p<2) (hu : u<2)
    (hyE : SevenColumn.carry E p=0)
    (heE : A=SevenColumn.lowDigit E 1+SevenColumn.lowDigit E p)
    (hyR : SevenColumn.carry R u=1)
    (heR : E=SevenColumn.lowDigit R 0+SevenColumn.lowDigit R u) :
    (A=13 ∧ E=6 ∧ p=0 ∧ R=13 ∧ u=0) ∨
    (A=17 ∧ E=8 ∧ p=0 ∧ R=14 ∧ u=0) ∨
    (A=18 ∧ E=8 ∧ p=1 ∧ R=14 ∧ u=0) := by
  rcases hA with rfl | rfl | rfl
  · have hfirst :=
      Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
        13 E 1 0 p (by decide) (by decide) (by decide)
        hE (by decide) hp hyE heE
    have hE6 : E=6 := by simpa using hfirst.1
    have hp0 : p=0 := by simpa using hfirst.2.1
    rw [hE6] at heR
    have hsecond :=
      Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
        6 R 0 1 u (by decide) (by decide) (by decide)
        hR (by decide) hu hyR heR
    have hR13 : R=13 := by simpa using hsecond.1
    have hu0 : u=0 := by simpa using hsecond.2.1
    exact Or.inl ⟨rfl,hE6,hp0,hR13,hu0⟩
  · have hfirst :=
      Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
        17 E 1 0 p (by decide) (by decide) (by decide)
        hE (by decide) hp hyE heE
    have hE8 : E=8 := by simpa using hfirst.1
    have hp0 : p=0 := by simpa using hfirst.2.1
    rw [hE8] at heR
    have hsecond :=
      Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
        8 R 0 1 u (by decide) (by decide) (by decide)
        hR (by decide) hu hyR heR
    have hR14 : R=14 := by simpa using hsecond.1
    have hu0 : u=0 := by simpa using hsecond.2.1
    exact Or.inr (Or.inl ⟨rfl,hE8,hp0,hR14,hu0⟩)
  · have hsmall : E+p<10 := by
      simp only [SevenColumn.carry] at hyE
      omega
    have hmod : (E+p)%10=E+p := Nat.mod_eq_of_lt hsmall
    have hlow : (E+1)%10<10 := Nat.mod_lt _ (by decide)
    have he : 18=(E+1)%10+(E+p) := by
      simpa only [SevenColumn.lowDigit,hmod] using heE
    have hE8 : E=8 := by omega
    have hp1 : p=1 := by omega
    rw [hE8] at heR
    have hsecond :=
      Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
        8 R 0 1 u (by decide) (by decide) (by decide)
        hR (by decide) hu hyR heR
    have hR14 : R=14 := by simpa using hsecond.1
    have hu0 : u=0 := by simpa using hsecond.2.1
    exact Or.inr (Or.inr ⟨rfl,hE8,hp1,hR14,hu0⟩)

private theorem lower_sixth_zero_port_impossible
    (B F R S n v : Nat) (hB : B≤17)
    (hyF : SevenColumn.carry F n=0)
    (heF : B=SevenColumn.lowDigit F 0+SevenColumn.lowDigit F n)
    (hyS : SevenColumn.carry S v=0)
    (heS : F=SevenColumn.lowDigit S 1+SevenColumn.lowDigit S v)
    (hR : 13≤R) (hbound : R≤S+8) : False := by
  have hFn : F+n<10 := by
    simp only [SevenColumn.carry] at hyF
    omega
  have hF0 : F<10 := by omega
  have hmF0 : F%10=F := Nat.mod_eq_of_lt hF0
  have hmFn : (F+n)%10=F+n := Nat.mod_eq_of_lt hFn
  have heF' : B=F+(F+n) := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,hmF0,hmFn] using heF
  have hF8 : F≤8 := by omega
  have hSv : S+v<10 := by
    simp only [SevenColumn.carry] at hyS
    omega
  have hmSv : (S+v)%10=S+v := Nat.mod_eq_of_lt hSv
  have heS' : F=(S+1)%10+(S+v) := by
    simpa only [SevenColumn.lowDigit,hmSv] using heS
  by_cases hS9 : S=9
  · have hv0 : v=0 := by omega
    rw [hS9,hv0] at heS'
    have hF9 : F=9 := by simpa using heS'
    omega
  · have hS1 : S+1<10 := by omega
    have hmS1 : (S+1)%10=S+1 := Nat.mod_eq_of_lt hS1
    rw [hmS1] at heS'
    omega

private theorem lower_sixth_one_port_result
    (B F S n v : Nat) (hB1 : 1≤B) (hB7 : B≤7)
    (hF : F<19) (hn : n<2)
    (hyF : SevenColumn.carry F n=1)
    (heF : B=SevenColumn.lowDigit F 0+SevenColumn.lowDigit F n)
    (hyS : SevenColumn.carry S v=0)
    (heS : F=SevenColumn.lowDigit S 1+SevenColumn.lowDigit S v)
    (hbound : 14≤S+8) : F=13 ∧ S=6 ∧ (B=6 ∨ B=7) := by
  have hS6 : 6≤S := by omega
  have hinverse :=
    Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
      B F 0 1 n hB1 (by omega) (by omega) hF (by decide) hn hyF heF
  have hFvalue : F=10+B/2 := by simpa using hinverse.1
  have hFbound : 10≤F ∧ F≤13 := by constructor <;> omega
  have hSv : S+v<10 := by
    simp only [SevenColumn.carry] at hyS
    omega
  have hmSv : (S+v)%10=S+v := Nat.mod_eq_of_lt hSv
  have heS' : F=(S+1)%10+(S+v) := by
    simpa only [SevenColumn.lowDigit,hmSv] using heS
  have hS9 : S≠9 := by
    intro h9
    have hv0 : v=0 := by omega
    rw [h9,hv0] at heS'
    have hF9 : F=9 := by simpa using heS'
    omega
  have hS1 : S+1<10 := by omega
  have hmS1 : (S+1)%10=S+1 := Nat.mod_eq_of_lt hS1
  rw [hmS1] at heS'
  have hF13 : F=13 := by omega
  have hSsix : S=6 := by omega
  have hB67 : B=6 ∨ B=7 := by omega
  exact ⟨hF13,hSsix,hB67⟩

private theorem low_nine_two_maps_lower_sixth
    (H C D E F R S A B : Nat)
    (hcases : (C=4 ∧ D=4) ∨ (C=9 ∧ D=4) ∨ (C=9 ∧ D=9))
    (h0 : NoOverflow [5,14,9,9,A,B] [2,17,C,D,E,F] 0 0)
    (h1 : NoOverflow [2,17,C,D,E,F] [1,8,9,9,R,S] 0 0)
    (hsharp : SelectedLowerSixthPairs H A B) :
    13≤R ∧ R≤14 ∧
    (R≤S+8 → C=9 ∧ D=9 ∧ E=8 ∧ F=13 ∧ R=14 ∧ S=6 ∧ A=18 ∧
      ((H=13 ∧ B=6) ∨ (H=17 ∧ B=7))) := by
  obtain ⟨z,hz,he,tail1⟩ :=
    (selectedFifthTailPrior% nongrowing_drop_four)
      2 17 C D 1 8 9 9 [E,F] [R,S] h1
  change D=9+SevenColumn.lowDigit 9 z at he
  simp only [SevenColumn.lowDigit] at he
  have hD9 : D=9 := by rcases hcases with h | h | h <;> omega
  have hC9 : C=9 := by rcases hcases with h | h | h <;> omega
  have hz1 : z=1 := by omega
  change NoOverflow [E,F] [R,S] 0 z at tail1
  rw [hz1] at tail1
  rw [hC9,hD9] at h0
  obtain ⟨w,hw,he0,tail0⟩ :=
    (selectedFifthTailPrior% nongrowing_drop_four)
      5 14 9 9 2 17 9 9 [A,B] [E,F] h0
  change 9=0+SevenColumn.lowDigit 9 w at he0
  simp only [SevenColumn.lowDigit,Nat.zero_add] at he0
  have hw0 : w=0 := by omega
  change NoOverflow [A,B] [E,F] 1 w at tail0
  rw [hw0] at tail0
  obtain ⟨p,n,hE,hF,hp,hn,hyE,heE,hyF,heF⟩ :=
    (selectedFifthTailPrior% nongrowing_two_cells) A B E F 1 0 tail0
  obtain ⟨u,v,hR,hS,hu,hv,hyR,heR,hyS,heS⟩ :=
    (selectedFifthTailPrior% nongrowing_two_cells) E F R S 0 1 tail1
  have _terminal_bounds : S<19 ∧ v<2 := ⟨hS,hv⟩
  have hnumeric := selected_lower_numeric_bounds H A B hsharp
  have hports := lower_sixth_first_sources A E R p u hnumeric.1
    hE hR hp hu hyE heE hyR heR
  have hbounds : 13≤R ∧ R≤14 := by
    rcases hports with ⟨_hA,_hE,_hp,hR13,_hu⟩ |
      ⟨_hA,_hE,_hp,hR14,_hu⟩ | ⟨_hA,_hE,_hp,hR14,_hu⟩
    · rw [hR13]
      exact ⟨by decide,by decide⟩
    · rw [hR14]
      exact ⟨by decide,by decide⟩
    · rw [hR14]
      exact ⟨by decide,by decide⟩
  refine ⟨hbounds.1,hbounds.2,?_⟩
  intro hbound
  rcases hports with ⟨_hA,hE6,hp0,hR13,hu0⟩ |
    ⟨_hA,hE8,hp0,hR14,hu0⟩ | ⟨hA18,hE8,hp1,hR14,hu0⟩
  · have hyF0 : SevenColumn.carry F n=0 := by simpa only [hp0] using hyF
    have heF0 : B=SevenColumn.lowDigit F 0+SevenColumn.lowDigit F n := by
      simpa only [hE6,SevenColumn.carry] using heF
    have hyS0 : SevenColumn.carry S v=0 := by simpa only [hu0] using hyS
    have heS1 : F=SevenColumn.lowDigit S 1+SevenColumn.lowDigit S v := by
      simpa only [hR13,SevenColumn.carry] using heS
    exact False.elim (lower_sixth_zero_port_impossible B F R S n v
      hnumeric.2.1 hyF0 heF0 hyS0 heS1 hbounds.1 hbound)
  · have hyF0 : SevenColumn.carry F n=0 := by simpa only [hp0] using hyF
    have heF0 : B=SevenColumn.lowDigit F 0+SevenColumn.lowDigit F n := by
      simpa only [hE8,SevenColumn.carry] using heF
    have hyS0 : SevenColumn.carry S v=0 := by simpa only [hu0] using hyS
    have heS1 : F=SevenColumn.lowDigit S 1+SevenColumn.lowDigit S v := by
      simpa only [hR14,SevenColumn.carry] using heS
    exact False.elim (lower_sixth_zero_port_impossible B F R S n v
      hnumeric.2.1 hyF0 heF0 hyS0 heS1 hbounds.1 hbound)
  · have hyF1 : SevenColumn.carry F n=1 := by simpa only [hp1] using hyF
    have heF0 : B=SevenColumn.lowDigit F 0+SevenColumn.lowDigit F n := by
      simpa only [hE8,SevenColumn.carry] using heF
    have hyS0 : SevenColumn.carry S v=0 := by simpa only [hu0] using hyS
    have heS1 : F=SevenColumn.lowDigit S 1+SevenColumn.lowDigit S v := by
      simpa only [hR14,SevenColumn.carry] using heS
    have hselected := hnumeric.2.2 hA18
    have hBbounds : 1≤B ∧ B≤7 := by
      rcases hselected with h2 | h13 | h17
      · rw [h2]
        exact ⟨by decide,by decide⟩
      · rw [h13.2]
        exact ⟨by decide,by decide⟩
      · rw [h17.2]
        exact ⟨by decide,by decide⟩
    obtain ⟨hF13,hS6,hB67⟩ := lower_sixth_one_port_result B F S n v
      hBbounds.1 hBbounds.2 hF hn hyF1 heF0 hyS0 heS1
      (by simpa only [hR14] using hbound)
    have hlast : (H=13 ∧ B=6) ∨ (H=17 ∧ B=7) := by
      rcases hselected with h2 | h13 | h17
      · rcases hB67 with h6 | h7
        · have hbad : (2:Nat)=6 := h2.symm.trans h6
          cases hbad
        · have hbad : (2:Nat)=7 := h2.symm.trans h7
          cases hbad
      · exact Or.inl h13
      · exact Or.inr h17
    exact ⟨hC9,hD9,hE8,hF13,hR14,hS6,hA18,hlast⟩

theorem same_actual_low_nine_two_maps_lower_sixth
    (t L H C D : Nat) (f e r : Nat → Nat)
    (hL : 6≤L)
    (he : Canonical (orbit 196 (t-1)) e L)
    (hr : Canonical (orbit 196 ((t-1)-1)) r L)
    (hmapE : ∀ i, i<L → nextColumns (columnSum e L) L i=columnSum f L i)
    (hmapR : ∀ i, i<L → nextColumns (columnSum r L) L i=columnSum e L i)
    (hmodeE : DecimalDigits.carry (columnSum e L) L=0)
    (hmodeR : DecimalDigits.carry (columnSum r L) L=0)
    (hpf : wordPrefix (columnSum f L) 4=[5,14,9,9])
    (hpe : wordPrefix (columnSum e L) 4=[2,17,C,D])
    (hpr : wordPrefix (columnSum r L) 4=[1,8,9,9])
    (hcases : (C=4 ∧ D=4) ∨ (C=9 ∧ D=4) ∨ (C=9 ∧ D=9))
    (hsharp : SelectedLowerSixthPairs H (columnSum f L 4) (columnSum f L 5)) :
    wordPrefix (columnSum e L) 6=[2,17,9,9,8,13] ∧
    wordPrefix (columnSum r L) 6=[1,8,9,9,14,6] ∧
    columnSum f L 4=18 ∧
    ((H=13 ∧ columnSum f L 5=6) ∨ (H=17 ∧ columnSum f L 5=7)) := by
  have hpf6 := (selectedFifthTailPrior% prefix_six_of_four) (columnSum f L) 5 14 9 9 hpf
  have hpe6 := (selectedFifthTailPrior% prefix_six_of_four) (columnSum e L) 2 17 C D hpe
  have hpr6 := (selectedFifthTailPrior% prefix_six_of_four) (columnSum r L) 1 8 9 9 hpr
  have hae := canonical_admissible _ _ _ he
  have har := canonical_admissible _ _ _ hr
  have hie := ((upperThirdPrior% image_six)
    (columnSum e L) L L f hL hmapE).trans hpf6
  have hir := ((upperThirdPrior% image_six)
    (columnSum r L) L L e hL hmapR).trans hpe6
  have hnoe := nongrowing_prefix (columnSum e L) L 6 _ hae hL hmodeE hie
  have hnor := nongrowing_prefix (columnSum r L) L 6 _ har hL hmodeR hir
  rw [hpe6] at hnoe
  rw [hpr6] at hnor
  have hjoint := low_nine_two_maps_lower_sixth H C D
    (columnSum e L 4) (columnSum e L 5)
    (columnSum r L 4) (columnSum r L 5)
    (columnSum f L 4) (columnSum f L 5) hcases hnoe hnor hsharp
  have hbound := Actual196HighFourthEighteenNongrowingCut.actual_one_eight_nine_nine_sixth_bound ((t-1)-1) L
    (columnSum r L 4) (columnSum r L 5) r hL hjoint.1 (by omega) hr hpr6
  obtain ⟨hC,hD,hE,hF,hR,hS,hA,hB⟩ := hjoint.2.2 hbound
  rw [hC,hD,hE,hF] at hpe6
  rw [hR,hS] at hpr6
  exact ⟨hpe6,hpr6,hA,hB⟩

def LowNineIncomingLowerSixthRestriction (t L H : Nat) (f : Nat → Nat) : Prop :=
  ∀ e r C D,
    Canonical (orbit 196 (t-1)) e L →
    Canonical (orbit 196 ((t-1)-1)) r L →
    (∀ i, i<L → nextColumns (columnSum e L) L i=columnSum f L i) →
    (∀ i, i<L → nextColumns (columnSum r L) L i=columnSum e L i) →
    DecimalDigits.carry (columnSum e L) L=0 →
    DecimalDigits.carry (columnSum r L) L=0 →
    wordPrefix (columnSum e L) 4=[2,17,C,D] →
    wordPrefix (columnSum r L) 4=[1,8,9,9] →
    ((C=4 ∧ D=4) ∨ (C=9 ∧ D=4) ∨ (C=9 ∧ D=9)) →
    wordPrefix (columnSum e L) 6=[2,17,9,9,8,13] ∧
    wordPrefix (columnSum r L) 6=[1,8,9,9,14,6] ∧
    columnSum f L 4=18 ∧
    ((H=13 ∧ columnSum f L 5=6) ∨ (H=17 ∧ columnSum f L 5=7))

def SixteenTwelveLowerSixthNongrowingCutAncestors
    (t L H : Nat) (d : Nat → Nat) : Prop :=
  SixteenTwelveLowerSixthAncestors t L H d ∧
  SixteenTwelveSelectedFifthAncestors t L H d ∧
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
    (columnSum f K 4=13 ∨ columnSum f K 4=17 ∨ columnSum f K 4=18) ∧
    (∀ q J,
      Canonical (orbit 196 (t-1-1-1-1-1-1)) q J →
      nextWidth (columnSum q J) J=K →
      (∀ i, i<K → nextColumns (columnSum q J) J i=columnSum f K i) →
      DecimalDigits.carry (columnSum q J) J=1 →
      5≤J ∧ J+1=K ∧ wordPrefix (columnSum q J) 4=[14,18,0,18] ∧
      DecimalDigits.carry (columnSum q J) 5=
        DecimalDigits.carry (columnSum q J) (J-4) ∧
      ((DecimalDigits.carry (columnSum q J) (J-4)=0 ∧
          (columnSum q J 4=4 ∨ columnSum q J 4=8) ∧
          columnSum f K 4=columnSum q J 4+9) ∨
       (DecimalDigits.carry (columnSum q J) (J-4)=1 ∧
          (columnSum q J 4=13 ∨ columnSum q J 4=17 ∨ columnSum q J 4=18) ∧
          columnSum f K 4=columnSum q J 4))) ∧
    ((H=13 ∨ H=17) →
      SelectedLowerSixthPairs H (columnSum f K 4) (columnSum f K 5) ∧
      (∀ q J,
        Canonical (orbit 196 (t-1-1-1-1-1-1)) q J →
        nextWidth (columnSum q J) J=K →
        (∀ i, i<K → nextColumns (columnSum q J) J i=columnSum f K i) →
        DecimalDigits.carry (columnSum q J) J=1 →
        GenuineLowerSixthPorts H K J f q)) ∧
    ((H=13 ∨ H=17) →
      LowNineIncomingLowerSixthRestriction (t-1-1-1-1-1) K H f)

theorem refine_sixteen_twelve_lower_sixth_nongrowing_cut
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveLowerSixthAncestors t L H d) :
    SixteenTwelveLowerSixthNongrowingCutAncestors t L H d := by
  have hcopy := old
  obtain ⟨previousSelected,previousPorts,previousGrowing,previous,a,b,c,e,K,f,
    ha,hb,hc,he,hK,hKL,hw,hmap,hgrow,hep,htail,hf,hprevious,
    hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,hftail,hgenuine,hports,
    hselected,hcallback,hlower⟩ := hcopy
  refine ⟨old,previousSelected,previousPorts,previousGrowing,previous,a,b,c,e,K,f,
    ha,hb,hc,he,hK,hKL,hw,hmap,hgrow,hep,htail,hf,hprevious,
    hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,hftail,hgenuine,hports,
    hselected,hcallback,hlower,?_⟩
  intro hH q r C D hq hr hmapQ hmapR hmodeQ hmodeR hpQ hpR hcases
  exact same_actual_low_nine_two_maps_lower_sixth (t-1-1-1-1-1) K H C D f q r
    hK6 hq hr hmapQ hmapR hmodeQ hmodeR hf.2.2.2.2.2.2.1
    hpQ hpR hcases (hlower hH).1

def HighFourthLowerSixthNongrowingCutHistory
    (t L b p : Nat) (d : Nat → Nat) : Prop :=
  HighFourthLowerSixthHistory t L b p d ∧
  HighFourthSelectedFifthHistory t L b p d ∧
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
    SixteenTwelveSelectedFifthAncestors ((t-1)-1) J (F+10) e ∧
    SixteenTwelveLowerSixthAncestors ((t-1)-1) J (F+10) e ∧
    SixteenTwelveLowerSixthNongrowingCutAncestors ((t-1)-1) J (F+10) e

theorem refine_high_fourth_lower_sixth_nongrowing_cut
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthLowerSixthHistory t L b p d) :
    HighFourthLowerSixthNongrowingCutHistory t L b p d := by
  have hcopy := old
  obtain ⟨previousSelected,previousPorts,previousGrowing,previous,u,K,e,J,F,
    hu,he,hL9,hKL,hJK,hJ8,huw,hew,hum,hem,hun,heg,hup,hep,hcases,
    hage0,hage1,hprevious,hpreviousTail,hgenuine,hports,hselected,hlower⟩ := hcopy
  have hnew := refine_sixteen_twelve_lower_sixth_nongrowing_cut
    ((t-1)-1) J (F+10) e hlower
  exact ⟨old,previousSelected,previousPorts,previousGrowing,previous,u,K,e,J,F,
    hu,he,hL9,hKL,hJK,hJ8,huw,hew,hum,hem,hun,heg,hup,hep,hcases,
    hage0,hage1,hprevious,hpreviousTail,hgenuine,hports,hselected,hlower,hnew⟩

theorem actual_fifteen_zero_seven_high_fourth_lower_sixth_nongrowing_cut
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthLowerSixthNongrowingCutHistory t L b p d := by
  have old := actual_fifteen_zero_seven_high_fourth_lower_sixth
    t L b p d hL hb hpbit hd hp
  exact refine_high_fourth_lower_sixth_nongrowing_cut t L b p d old

end Actual196HighFourthLowerSixthNongrowingCut

#print axioms Actual196HighFourthLowerSixthNongrowingCut.same_actual_low_nine_two_maps_lower_sixth
#print axioms Actual196HighFourthLowerSixthNongrowingCut.refine_sixteen_twelve_lower_sixth_nongrowing_cut
#print axioms Actual196HighFourthLowerSixthNongrowingCut.refine_high_fourth_lower_sixth_nongrowing_cut
#print axioms Actual196HighFourthLowerSixthNongrowingCut.actual_fifteen_zero_seven_high_fourth_lower_sixth_nongrowing_cut
