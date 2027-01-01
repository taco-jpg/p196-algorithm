import P196.Actual196HighFourthEighteenSharp

/-!
The SAME actual low-nine nongrowing history in the H18 arm loses three
of its four tail pairs. Its head-one ancestor must have a genuine growing
predecessor; the sixth emission forces the remaining pair. All original
whole records and both incoming modes are retained.
-/
namespace Actual196HighFourthEighteenNongrowingCut

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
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

private theorem low_nine_growing_sixth_balance
    (A B : Nat) (s : List Nat) (hA : 13≤A) (hA15 : A≤15)
    (h : OverflowTail [8,9,9,A,B] s 10 1 1) :
    A≤B+8 := by
  obtain ⟨a,u,s1,_hs0,ha,hu,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨b,v,s2,_hs1,hb,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨c,w,s3,_hs2,hc,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨d,z,s4,_hs3,hd,hz,hy3,he3,tail3⟩ := overflow_uncons tail2
  obtain ⟨e,r,_s5,_hs4,_he,hr,hy4,he4,_tail4⟩ := overflow_uncons tail3
  obtain ⟨haeq,halo⟩ := growing_source_balance 1 7 1 a u v
    (by decide) (by decide) (by decide) ha hu hv hy0 he0 hy1
  rw [haeq] at hy1
  rw [halo,haeq] at he1
  obtain ⟨hbeq,hblo⟩ := growing_source_balance 7 2 u b v w
    (by decide) (by decide) hu hb hv hw hy1 he1 hy2
  have hbn : SevenColumn.carry b (SevenColumn.carry a 1)=v := by
    rw [halo]
    exact hblo
  rw [hbeq] at hy2
  rw [hbn,hbeq] at he2
  obtain ⟨hceq,hclo⟩ := growing_source_balance 2 7 v c w z
    (by decide) (by decide) hv hc hw hz hy2 he2 hy3
  have hcn : SevenColumn.carry c
      (SevenColumn.carry b (SevenColumn.carry a 1))=w := by
    rw [hbn]
    exact hclo
  rw [hceq] at hy3
  rw [hcn,hceq] at he3
  have he3' : 7+(A-7)=SevenColumn.lowDigit d w+
      SevenColumn.lowDigit (7+9*w) z := by
    rw [show 7+(A-7)=A by omega]
    exact he3
  obtain ⟨hdeq,hdlo⟩ := growing_source_balance 7 (A-7) w d z r
    (by omega) (by omega) hw hd hz hr hy3 he3' hy4
  have hdn : SevenColumn.carry d
      (SevenColumn.carry c
        (SevenColumn.carry b (SevenColumn.carry a 1)))=z := by
    rw [hcn]
    exact hdlo
  rw [hdeq] at hy4
  rw [hdn,hdeq] at he4
  have hbound := growing_output_bounds (A-7) z B e r hz hr hy4 he4
  omega

theorem actual_one_eight_nine_nine_sixth_bound
    (t L A B : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hA : 13≤A) (hA15 : A≤15)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,8,9,9,A,B]) :
    A≤B+8 := by
  have hhead : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : columnSum d L 1=8 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h4 : columnSum d L 4=A :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have hL7 : 7≤L := by
    by_cases hlarge : 7≤L
    · exact hlarge
    · have h6 : L=6 := by omega
      have hs := columnSum_symmetric d L 1 (by omega)
      rw [show L-1-1=4 by omega] at hs
      omega
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change DecimalDigits.carry q K=1 at ho
  have hKL : K+1=L := by simpa [nextWidth,ho] using hw
  have hK6 : 6≤K := by omega
  have hip := ((upperThirdPrior% image_six) q K L d hL hmap).trans hp
  have h0o : nextColumns q K 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hip
  have h1o : nextColumns q K 1=8 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hip
  have h2o : nextColumns q K 2=9 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hip
  have h3o : nextColumns q K 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hip
  have hip4 : wordPrefix (nextColumns q K) 4=[1,8,9,9] := by
    rw [prefix_four,h0o,h1o,h2o,h3o]
  have hf := growing_four_frame 1 8 9 9 (by decide) (by decide)
    q K ha (by omega) ho hip4
  have htail := actual_overflowTail q K 1 5 ha (by decide) hK6 ho
  have hidx : K-1+1=K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 5) (segment q 1 5)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hip
  change segment (nextColumns q K) 1 5=[8,9,9,A,B] at hrest
  rw [hrest,hf.1] at htail
  change OverflowTail [8,9,9,A,B] (segment q 1 5) 10 1 1 at htail
  exact low_nine_growing_sixth_balance A B _ hA hA15 htail

private theorem low_nine_two_maps_eighteen
    (C D E F R S A B : Nat)
    (hcases : (C=4 ∧ D=4) ∨ (C=9 ∧ D=4) ∨ (C=9 ∧ D=9))
    (h0 : NoOverflow [5,14,9,9,A,B] [2,17,C,D,E,F] 0 0)
    (h1 : NoOverflow [2,17,C,D,E,F] [1,8,9,9,R,S] 0 0)
    (hsharp : (A=13 ∧ (B=12 ∨ B=17)) ∨
      (A=18 ∧ (B=2 ∨ B=7))) :
    13≤R ∧ R≤14 ∧
    (R≤S+8 → C=9 ∧ D=9 ∧ E=8 ∧ F=13 ∧ R=14 ∧ S=6 ∧ A=18 ∧ B=7) := by
  obtain ⟨z,hz,he,tail1⟩ :=
    (eighteenTailPrior% nongrowing_drop_four)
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
    (eighteenTailPrior% nongrowing_drop_four)
      5 14 9 9 2 17 9 9 [A,B] [E,F] h0
  change 9=0+SevenColumn.lowDigit 9 w at he0
  simp only [SevenColumn.lowDigit,Nat.zero_add] at he0
  have hw0 : w=0 := by omega
  change NoOverflow [A,B] [E,F] 1 w at tail0
  rw [hw0] at tail0
  obtain ⟨p,n,hE,hF,hp,hn,hyE,heE,hyF,heF⟩ :=
    (eighteenTailPrior% nongrowing_two_cells) A B E F 1 0 tail0
  obtain ⟨u,v,hR,hS,hu,hv,hyR,heR,hyS,heS⟩ :=
    (eighteenTailPrior% nongrowing_two_cells) E F R S 0 1 tail1
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at
    hyE heE hyF heF hyR heR hyS heS
  have hbounds : 13≤R ∧ R≤14 := by
    constructor <;>
      (rcases hsharp with ⟨rfl,hB⟩ | ⟨rfl,hB⟩ <;>
       rcases hB with rfl | rfl <;> omega)
  refine ⟨hbounds.1,hbounds.2,?_⟩
  intro hbound
  refine ⟨hC9,hD9,?_⟩
  rcases hsharp with ⟨rfl,hB⟩ | ⟨rfl,hB⟩ <;>
    rcases hB with rfl | rfl
  all_goals exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem same_actual_low_nine_two_maps_eighteen
    (t L C D : Nat) (f e r : Nat → Nat)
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
    (hsharp : (columnSum f L 4=13 ∧
        (columnSum f L 5=12 ∨ columnSum f L 5=17)) ∨
      (columnSum f L 4=18 ∧
        (columnSum f L 5=2 ∨ columnSum f L 5=7))) :
    wordPrefix (columnSum e L) 6=[2,17,9,9,8,13] ∧
    wordPrefix (columnSum r L) 6=[1,8,9,9,14,6] ∧
    columnSum f L 4=18 ∧ columnSum f L 5=7 := by
  have hpf6 := (eighteenTailPrior% prefix_six_of_four) (columnSum f L) 5 14 9 9 hpf
  have hpe6 := (eighteenTailPrior% prefix_six_of_four) (columnSum e L) 2 17 C D hpe
  have hpr6 := (eighteenTailPrior% prefix_six_of_four) (columnSum r L) 1 8 9 9 hpr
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
  have hjoint := low_nine_two_maps_eighteen C D
    (columnSum e L 4) (columnSum e L 5)
    (columnSum r L 4) (columnSum r L 5)
    (columnSum f L 4) (columnSum f L 5) hcases hnoe hnor hsharp
  have hbound := actual_one_eight_nine_nine_sixth_bound ((t-1)-1) L
    (columnSum r L 4) (columnSum r L 5) r hL hjoint.1 (by omega) hr hpr6
  obtain ⟨hC,hD,hE,hF,hR,hS,hA,hB⟩ := hjoint.2.2 hbound
  rw [hC,hD,hE,hF] at hpe6
  rw [hR,hS] at hpr6
  exact ⟨hpe6,hpr6,hA,hB⟩

def LowNineIncomingEighteenRestriction (t L : Nat) (f : Nat → Nat) : Prop :=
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
    columnSum f L 4=18 ∧ columnSum f L 5=7

def SixteenTwelveEighteenNongrowingCutAncestors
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
    (H=18 → LowNineIncomingEighteenRestriction (t-1-1-1-1-1) K f)

theorem refine_sixteen_twelve_eighteen_nongrowing_cut
    (t L H : Nat) (d : Nat → Nat)
    (old : SixteenTwelveEighteenGuardedAncestors t L H d) :
    SixteenTwelveEighteenNongrowingCutAncestors t L H d := by
  have hcopy := old
  obtain ⟨previousPorts,previousGrowing,previous,a,b,c,e,K,f,ha,hb,hc,he,hK,hKL,hw,hmap,
    hgrow,hep,htail,hf,hprevious,hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,
    hftail,hgenuine,hports,hguard⟩ := hcopy
  refine ⟨old,previousPorts,previousGrowing,previous,a,b,c,e,K,f,ha,hb,hc,he,hK,hKL,hw,hmap,
    hgrow,hep,htail,hf,hprevious,hage0,hage1,hage2,hage3,hage4,hL7,hK6,hfifth,
    hftail,hgenuine,hports,hguard,?_⟩
  intro hH18 q r C D hq hr hmapQ hmapR hmodeQ hmodeR hpQ hpR hcases
  exact same_actual_low_nine_two_maps_eighteen (t-1-1-1-1-1) K C D f q r
    hK6 hq hr hmapQ hmapR hmodeQ hmodeR hf.2.2.2.2.2.2.1
    hpQ hpR hcases (hguard hH18).1

def HighFourthEighteenNongrowingCutHistory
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
    SixteenTwelveEighteenNongrowingCutAncestors ((t-1)-1) J (F+10) e

theorem refine_high_fourth_eighteen_nongrowing_cut
    (t L b p : Nat) (d : Nat → Nat)
    (old : HighFourthEighteenGuardedHistory t L b p d) :
    HighFourthEighteenNongrowingCutHistory t L b p d := by
  have hcopy := old
  obtain ⟨previousPorts,previousGrowing,previous,u,K,e,J,F,hu,he,hL9,hKL,hJK,hJ8,
    huw,hew,hum,hem,hun,heg,hup,hep,hcases,hage0,hage1,hprevious,hpreviousTail,
    hgenuine,hports,hguard⟩ := hcopy
  have hnew := refine_sixteen_twelve_eighteen_nongrowing_cut ((t-1)-1) J (F+10) e hguard
  exact ⟨old,previousPorts,previousGrowing,previous,u,K,e,J,F,hu,he,hL9,hKL,hJK,hJ8,
    huw,hew,hum,hem,hun,heg,hup,hep,hcases,hage0,hage1,hprevious,hpreviousTail,
    hgenuine,hports,hguard,hnew⟩

theorem actual_fifteen_zero_seven_high_fourth_eighteen_nongrowing_cut
    (t L b p : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hb : b<2) (hpbit : p<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,15,14,7+b+9*p]) :
    HighFourthEighteenNongrowingCutHistory t L b p d := by
  have old := actual_fifteen_zero_seven_high_fourth_eighteen_guarded
    t L b p d hL hb hpbit hd hp
  exact refine_high_fourth_eighteen_nongrowing_cut t L b p d old

end Actual196HighFourthEighteenNongrowingCut

#print axioms Actual196HighFourthEighteenNongrowingCut.actual_one_eight_nine_nine_sixth_bound
#print axioms Actual196HighFourthEighteenNongrowingCut.same_actual_low_nine_two_maps_eighteen
#print axioms Actual196HighFourthEighteenNongrowingCut.refine_sixteen_twelve_eighteen_nongrowing_cut
#print axioms Actual196HighFourthEighteenNongrowingCut.refine_high_fourth_eighteen_nongrowing_cut
#print axioms Actual196HighFourthEighteenNongrowingCut.actual_fifteen_zero_seven_high_fourth_eighteen_nongrowing_cut
