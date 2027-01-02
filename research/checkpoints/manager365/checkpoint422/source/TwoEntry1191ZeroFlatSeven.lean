import P196.Direct196Nongrowth.TwoEntry1191ZeroFlatOneExcluded
import Actual196FirstHitIncomingElevenTemporalCore

/-!
SOURCE_ONLY_UNCOMPILED.
The retained flat-head1 branch has the SAME prefix1/7/7/7 and true zero
ordinary/reflected cuts. Its actual incoming row at t-6 grows from head10.
The original TenEntrySecond enrichment is not imported: it requires the
different second-column corridor8/16/13/7, whereas this corridor is7/14/9/9.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroFlatSeven

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization SevenColumnKernel.PalindromeBridge
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntry1191Deviation
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.TwoEntry1191ZeroGrowingImage
open Direct196Nongrowth.TwoEntry1191ZeroPairExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFlatReturn
open Direct196Nongrowth.TwoEntry1191ZeroFlatOneExcluded

set_option autoImplicit false
set_option Elab.async false

/-- One actual flat cell with the genuine outgoing reflected cut0. -/
private theorem flat_fourteen_seven_cell
    (q v : Nat → Nat) (K j : Nat)
    (admissible : Admissible K q) (room : j<K)
    (flat : carry q K=0)
    (same : ∀ k,k<K → nextColumns q K k=v k)
    (low : carry q j=0) (far : carry q (K-j)=0)
    (value : v j=14) :
    q j=7 ∧ carry q (j+1)=0 ∧ carry q (K-1-j)=0 := by
  have row := folded_emission_no_overflow q K j room
    admissible.2.2.2.1 flat
  have stepCell := folded_carry_transition q K j room
    admissible.2.2.2.1
  rw [same j room,value,low,Nat.add_zero] at row
  rw [low,Nat.add_zero,far] at stepCell
  have bound := admissible.2.2.1 j room
  have farBit := carry_bounded q K admissible.2.2.1
    (K-1-j) (by omega)
  omega

/-- Full actual head1 ports through the fourth coefficient. -/
def OneSevenPorts (q : Nat → Nat) (K : Nat) : Prop :=
  q 0=1 ∧ q 1=7 ∧ q 2=7 ∧ q 3=7 ∧ carry q K=0 ∧
  carry q 1=0 ∧ carry q 2=0 ∧ carry q 3=0 ∧ carry q 4=0 ∧
  carry q (K-1)=0 ∧ carry q (K-2)=0 ∧
  carry q (K-3)=0 ∧ carry q (K-4)=0

theorem same_flat_one_seven_ports
    (q v : Nat → Nat) (K : Nat)
    (admissible : Admissible K q) (room : 5≤K)
    (flat : carry q K=0) (head : q 0=1)
    (farOne : carry q (K-1)=0)
    (same : ∀ j,j<K → nextColumns q K j=v j)
    (second : v 1=14) (third : v 2=14) (fourth : v 3=14) :
    OneSevenPorts q K := by
  have lowOne : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [head]
  have cellOne := flat_fourteen_seven_cell q v K 1
    admissible (by omega) flat same lowOne farOne second
  have farTwo : carry q (K-2)=0 := by
    simpa only [show K-1-1=K-2 by omega] using cellOne.2.2
  have cellTwo := flat_fourteen_seven_cell q v K 2
    admissible (by omega) flat same cellOne.2.1 farTwo third
  have farThree : carry q (K-3)=0 := by
    simpa only [show K-1-2=K-3 by omega] using cellTwo.2.2
  have cellThree := flat_fourteen_seven_cell q v K 3
    admissible (by omega) flat same cellTwo.2.1 farThree fourth
  have farFour : carry q (K-4)=0 := by
    simpa only [show K-1-3=K-4 by omega] using cellThree.2.2
  exact ⟨head,cellOne.1,cellTwo.1,cellThree.1,flat,lowOne,
    cellOne.2.1,cellTwo.2.1,cellThree.2.1,farOne,farTwo,farThree,farFour⟩

/-- The three reflected bits are the actual cuts of the SAME incoming
source, not independent choices. In particular the third1/10 alias remains. -/
def TenSevenImagePorts (q : Nat → Nat) (J : Nat) : Prop :=
  4≤J ∧ carry q J=1 ∧ q 0=10 ∧ carry q 1=1 ∧
  q 1=6+9*carry q (J-1) ∧ carry q 2=carry q (J-1) ∧
  q 2=1+9*carry q (J-2) ∧ carry q 3=carry q (J-2) ∧
  q 3=6+9*carry q (J-3) ∧ carry q 4=carry q (J-3) ∧
  carry q (J-1)≤1 ∧ carry q (J-2)≤1 ∧ carry q (J-3)≤1

/-- Both genuine canonical width modes are considered before the head10
source is selected. The delayed emissions use their original reflected ports. -/
theorem canonical_one_seven_incoming
    (n N J H : Nat) (p h : Nat → Nat)
    (before : Canonical n p J) (after : Canonical N h H)
    (stepEquation : step n=N) (room : 5≤H)
    (ports : OneSevenPorts (columnSum h H) H) :
    OneSevenPorts (columnSum h H) H ∧
    SameIncomingDigits p h J H ∧ H=J+1 ∧
    TenSevenImagePorts (columnSum p J) J := by
  have edge := canonical_step_digits n N J H p h before after stepEquation
  let q := columnSum p J
  have admissible : Admissible J q := canonical_admissible n p J before
  have sourcePositive := admissible.1
  have positive := admissible.2.1
  have headBound := admissible.2.2.1 0 (by omega)
  have lowOneBit := carry_bounded q J admissible.2.2.1 1 (by omega)
  have farOneBit := carry_bounded q J admissible.2.2.1 (J-1) (by omega)
  obtain ⟨head,second,third,fourth,_hFlat,_hLowOne,_hLowTwo,
    _hLowThree,_hLowFour,_hFarOne,_hFarTwo,_hFarThree,_hFarFour⟩ := ports
  rcases edge.digits with ⟨flat,width,_digits⟩ | ⟨growing,width,_digits⟩
  · have headRow := folded_emission_no_overflow q J 0 (by omega)
      admissible.2.2.2.1 flat
    have headHigh := (folded_carry_transition q J 0 (by omega)
      admissible.2.2.2.1).2
    have zero : carry q 0=0 := rfl
    rw [edge.columns 0 (by omega),head,Nat.sub_zero,zero,Nat.add_zero]
      at headRow
    rw [Nat.sub_zero,flat] at headHigh
    exfalso
    omega
  · have sourceRoom : 4≤J := by omega
    have headRow := next_column_overflow_outer q J (by omega) growing
    rw [edge.columns 0 (by omega),head] at headRow
    have qHead : q 0=10 := by omega
    have lowOne : carry q 1=1 := by omega
    have emit (j : Nat) (positiveJ : 0<j) (hj : j<J) :
        columnSum h H j=(q j+carry q j)%10+
          (q (j-1)+carry q (J-j))%10 := by
      have emission := folded_emission_overflow q J j hj growing
      rw [extended,if_pos (by omega : J-j<J),output] at emission
      have mirror := admissible.2.2.2.1 (j-1) (by omega)
      rw [show J-1-(j-1)=J-j by omega] at mirror
      rw [← mirror,edge.columns j (by omega)] at emission
      exact emission
    have secondRow := emit 1 (by decide) (by omega)
    change columnSum h H 1=(q 1+carry q 1)%10+
      (q 0+carry q (J-1))%10 at secondRow
    rw [second,lowOne,qHead] at secondRow
    have secondStep := folded_carry_transition q J 1 (by omega)
      admissible.2.2.2.1
    rw [show J-1-1=J-2 by omega,lowOne] at secondStep
    have secondBound := admissible.2.2.1 1 (by omega)
    have farTwoBit := carry_bounded q J admissible.2.2.1 (J-2) (by omega)
    have qSecond : q 1=6+9*carry q (J-1) := by omega
    have lowTwo : carry q 2=carry q (J-1) := by omega
    have thirdRow := emit 2 (by decide) (by omega)
    change columnSum h H 2=(q 2+carry q 2)%10+
      (q 1+carry q (J-2))%10 at thirdRow
    rw [third] at thirdRow
    have thirdStep := folded_carry_transition q J 2 (by omega)
      admissible.2.2.2.1
    rw [show J-1-2=J-3 by omega] at thirdStep
    have thirdBound := admissible.2.2.1 2 (by omega)
    have farThreeBit := carry_bounded q J admissible.2.2.1 (J-3) (by omega)
    have qThird : q 2=1+9*carry q (J-2) := by omega
    have lowThree : carry q 3=carry q (J-2) := by omega
    have fourthRow := emit 3 (by decide) (by omega)
    change columnSum h H 3=(q 3+carry q 3)%10+
      (q 2+carry q (J-3))%10 at fourthRow
    rw [fourth] at fourthRow
    have fourthStep := folded_carry_transition q J 3 (by omega)
      admissible.2.2.2.1
    rw [show J-1-3=J-4 by omega] at fourthStep
    have fourthBound := admissible.2.2.1 3 (by omega)
    have farFourBit := carry_bounded q J admissible.2.2.1 (J-4) (by omega)
    have qFourth : q 3=6+9*carry q (J-3) := by omega
    have lowFour : carry q 4=carry q (J-3) := by omega
    exact ⟨ports,edge,width,sourceRoom,growing,qHead,lowOne,
      qSecond,lowTwo,qThird,lowThree,qFourth,lowFour,
      farOneBit,farTwoBit,farThreeBit⟩

/-- The old head1 ports remain first. Its real incoming canonical row is
constructed at t-6, with the clock equality derived internally. -/
theorem actual_one_seven_incoming
    (t K : Nat) (h : Nat → Nat) (time : 110≤t)
    (canonical : Canonical (orbit 196 (t-5)) h K)
    (room : 5≤K) (ports : OneSevenPorts (columnSum h K) K) :
    OneSevenPorts (columnSum h K) K ∧
    ∃ (p : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (t-6)) p J ∧
      SameIncomingDigits p h J K ∧ K=J+1 ∧
      TenSevenImagePorts (columnSum p J) J := by
  obtain ⟨p,J,pCanonical⟩ := canonical_exists (orbit 196 (t-6))
    (orbit_positive 196 (by decide) (t-6))
  have stepEquation : step (orbit 196 (t-6))=orbit 196 (t-5) := by
    calc
      step (orbit 196 (t-6))=orbit 196 (t-6+1) := rfl
      _=orbit 196 (t-5) := by rw [show t-6+1=t-5 by omega]
  have derived := canonical_one_seven_incoming
    (orbit 196 (t-6)) (orbit 196 (t-5)) J K p h
    pCanonical canonical stepEquation room ports
  exact ⟨ports,p,J,pCanonical,derived.2.1,derived.2.2.1,derived.2.2.2⟩

/- The following two private declarations are literal donors from the
original083cf7 Actual196OuterTenTemporalEntryCore. -/
private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

private theorem actual_representation (t : Nat) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 t) e (ActualWidth t) ∧
      (∀ i, i < ActualWidth t →
        columnSum e (ActualWidth t) i = ActualColumns t i) := by
  exact iterPairs_representation 196 SeedDigits (columnSum SeedDigits 3) 3 t
    seed_canonical (fun _ _ => rfl)

/-- Uniqueness is transported only at bounded physical indices and their
reflections. No equality of arbitrary Nat-function tails is asserted. -/
private theorem canonical_actual_alignment
    (t W : Nat) (d : Nat → Nat)
    (canonical : Canonical (orbit 196 t) d W) :
    ActualWidth t=W ∧
    (∀ j,j<W → ActualColumns t j=columnSum d W j) ∧
    (∀ j,j≤W → carry (ActualColumns t) j=carry (columnSum d W) j) := by
  obtain ⟨e,eCanonical,columns⟩ := actual_representation t
  have unique := SevenColumnKernel.PalindromeBridge.canonical_unique
    eCanonical canonical
  have width : ActualWidth t=W := unique.1
  have digits : ∀ j,j<W → e j=d j := by
    intro j hj
    exact unique.2 j (by omega)
  rw [width] at columns
  have cells : ∀ j,j<W → ActualColumns t j=columnSum d W j := by
    intro j hj
    have mirror : W-1-j<W := by omega
    calc
      ActualColumns t j=columnSum e W j := (columns j hj).symm
      _=columnSum d W j := by
        simp only [columnSum,reflected,digits j hj,digits (W-1-j) mirror]
  exact ⟨width,cells,carry_congr_upto (ActualColumns t) (columnSum d W) W cells⟩

/-- This is the original generic OuterElevenEntry corridor on SAME clocks.
Its actual second-column profile is7/14/9/9, so the a1c TenEntrySecond
enrichment (8/16/13/7) is not a consumer for this history. -/
theorem same_four_step_actual_outer_entry
    (t J K : Nat) (p h v w g : Nat → Nat)
    (time : 110≤t)
    (pCanonical : Canonical (orbit 196 (t-6)) p J)
    (hCanonical : Canonical (orbit 196 (t-5)) h K)
    (vCanonical : Canonical (orbit 196 (t-4)) v K)
    (wCanonical : Canonical (orbit 196 (t-3)) w K)
    (gCanonical : Canonical (orbit 196 (t-2)) g K)
    (width : K=J+1)
    (pPorts : TenSevenImagePorts (columnSum p J) J)
    (hPorts : OneSevenPorts (columnSum h K) K)
    (vFlat : carry (columnSum v K) K=0)
    (vPorts : FlatFiveNineTenNineAt (columnSum v K) K)
    (vSecond : columnSum v K 1=14)
    (wFlat : carry (columnSum w K) K=0)
    (wPorts : Predecessor1191Ports (columnSum w K) K)
    (wSecond : columnSum w K 1=9)
    (gHead : columnSum g K 0=11) (gSecond : columnSum g K 1=9) :
    OuterElevenEntry (t-2) ∧
    ActualColumns (t-5) 1=7 ∧ ActualColumns (t-4) 1=14 ∧
    ActualColumns (t-3) 1=9 ∧ ActualColumns (t-2) 1=9 := by
  have pAligned := canonical_actual_alignment (t-6) J p pCanonical
  have hAligned := canonical_actual_alignment (t-5) K h hCanonical
  have vAligned := canonical_actual_alignment (t-4) K v vCanonical
  have wAligned := canonical_actual_alignment (t-3) K w wCanonical
  have gAligned := canonical_actual_alignment (t-2) K g gCanonical
  obtain ⟨pRoom,pGrowing,pHead,_pLowOne,_pSecond,_pLowTwo,_pThird,
    _pLowThree,_pFourth,_pLowFour,_pFarOne,_pFarTwo,_pFarThree⟩ := pPorts
  obtain ⟨hHead,hSecond,_hThird,_hFourth,hFlat,_hLowOne,_hLowTwo,
    _hLowThree,_hLowFour,hFarOne,_hFarTwo,_hFarThree,_hFarFour⟩ := hPorts
  have pHeadA : ActualHead (t-6)=10 :=
    (pAligned.2.1 0 (by omega)).trans pHead
  have hHeadA : ActualHead (t-5)=1 :=
    (hAligned.2.1 0 (by omega)).trans hHead
  have vHeadA : ActualHead (t-4)=2 :=
    (vAligned.2.1 0 (by omega)).trans vPorts.1
  have wHeadA : ActualHead (t-3)=5 :=
    (wAligned.2.1 0 (by omega)).trans wPorts.1
  have gHeadA : ActualHead (t-2)=11 :=
    (gAligned.2.1 0 (by omega)).trans gHead
  have pGrowA : ActualGrowth (t-6)=1 := by
    change carry (ActualColumns (t-6)) (ActualWidth (t-6))=1
    rw [pAligned.1]
    exact (pAligned.2.2 J (by omega)).trans pGrowing
  have hFlatA : ActualGrowth (t-5)=0 := by
    change carry (ActualColumns (t-5)) (ActualWidth (t-5))=0
    rw [hAligned.1]
    exact (hAligned.2.2 K (by omega)).trans hFlat
  have vFlatA : ActualGrowth (t-4)=0 := by
    change carry (ActualColumns (t-4)) (ActualWidth (t-4))=0
    rw [vAligned.1]
    exact (vAligned.2.2 K (by omega)).trans vFlat
  have wFlatA : ActualGrowth (t-3)=0 := by
    change carry (ActualColumns (t-3)) (ActualWidth (t-3))=0
    rw [wAligned.1]
    exact (wAligned.2.2 K (by omega)).trans wFlat
  have hHighA : ActualHigh (t-5)=0 := by
    change carry (ActualColumns (t-5)) (ActualWidth (t-5)-1)=0
    rw [hAligned.1]
    exact (hAligned.2.2 (K-1) (by omega)).trans hFarOne
  have vHighA : ActualHigh (t-4)=1 := by
    change carry (ActualColumns (t-4)) (ActualWidth (t-4)-1)=1
    rw [vAligned.1]
    exact (vAligned.2.2 (K-1) (by omega)).trans vPorts.2.2.1
  have wHighA : ActualHigh (t-3)=1 := by
    change carry (ActualColumns (t-3)) (ActualWidth (t-3)-1)=1
    rw [wAligned.1]
    exact (wAligned.2.2 (K-1) (by omega)).trans wPorts.2.2.1
  have joinOne : t-6+1=t-5 := by omega
  have joinTwo : t-6+2=t-4 := by omega
  have joinThree : t-6+3=t-3 := by omega
  have entry : OuterElevenEntry (t-2) := by
    refine Or.inr ⟨t-6,by omega,pHeadA,?_,?_,?_,gHeadA,pGrowA,
      ?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [joinOne] using hHeadA
    · simpa only [joinTwo] using vHeadA
    · simpa only [joinThree] using wHeadA
    · simpa only [joinOne] using hFlatA
    · simpa only [joinTwo] using vFlatA
    · simpa only [joinThree] using wFlatA
    · simpa only [joinOne] using hHighA
    · simpa only [joinTwo] using vHighA
    · simpa only [joinThree] using wHighA
    · rw [gAligned.1,pAligned.1]
      exact width
  exact ⟨entry,(hAligned.2.1 1 (by omega)).trans hSecond,
    (vAligned.2.1 1 (by omega)).trans vSecond,
    (wAligned.2.1 1 (by omega)).trans wSecond,
    (gAligned.2.1 1 (by omega)).trans gSecond⟩

/-- Whole old same-h record first. The flat-head1 arm is enriched on that
same h; the growing-head11 return record is unchanged. -/
def FlatSevenActualAt
    (t K : Nat) (v w g : Nat → Nat) : Prop :=
  FlatZeroResolvedAt t K v w g ∧
  ∃ (h : Nat → Nat) (H : Nat),
    Canonical (orbit 196 (t-5)) h H ∧
    SameIncomingDigits h v H K ∧ 5≤H ∧
    ((H=K ∧ OneSevenPorts (columnSum h H) H ∧
        columnSum v K 1=14 ∧ columnSum v K 2=14 ∧
        columnSum v K 3=14 ∧ carry (columnSum v K) 4=1 ∧
        ∃ (p : Nat → Nat) (J : Nat),
          Canonical (orbit 196 (t-6)) p J ∧
          SameIncomingDigits p h J H ∧ H=J+1 ∧
          TenSevenImagePorts (columnSum p J) J ∧
          OuterElevenEntry (t-2) ∧
          ActualColumns (t-5) 1=7 ∧ ActualColumns (t-4) 1=14 ∧
          ActualColumns (t-3) 1=9 ∧ ActualColumns (t-2) 1=9) ∨
     GrowingFlatZeroReturnAt
       (columnSum h H) (columnSum v K) (columnSum w K) (columnSum g K) H K)

theorem same_actual_flat_seven
    (t K : Nat) (v w g : Nat → Nat) (time : 110≤t)
    (vCanonical : Canonical (orbit 196 (t-4)) v K)
    (wCanonical : Canonical (orbit 196 (t-3)) w K)
    (gCanonical : Canonical (orbit 196 (t-2)) g K)
    (vFlat : carry (columnSum v K) K=0)
    (vPorts : FlatFiveNineTenNineAt (columnSum v K) K)
    (wFlat : carry (columnSum w K) K=0)
    (wPorts : Predecessor1191Ports (columnSum w K) K)
    (wSecond : columnSum w K 1=9)
    (gHead : columnSum g K 0=11) (gSecond : columnSum g K 1=9)
    (held : FlatZeroResolvedAt t K v w g) :
    FlatSevenActualAt t K v w g := by
  obtain ⟨_old,h,H,hCanonical,hv,hRoom,modes⟩ := held
  refine ⟨held,h,H,hCanonical,hv,hRoom,?_⟩
  rcases modes with flat | growing
  · obtain ⟨width,hFlat,hHead,_hLowOne,hFarOne,
      vSecond,vThird,vFourth,vLowFour⟩ := flat
    subst H
    have ports := same_flat_one_seven_ports (columnSum h K)
      (columnSum v K) K
      (canonical_admissible (orbit 196 (t-5)) h K hCanonical)
      hRoom hFlat hHead hFarOne hv.columns vSecond vThird vFourth
    obtain ⟨_ports,p,J,pCanonical,ph,pWidth,pPorts⟩ :=
      actual_one_seven_incoming t K h time hCanonical hRoom ports
    have actualEntry := same_four_step_actual_outer_entry t J K p h v w g
      time pCanonical hCanonical vCanonical wCanonical gCanonical
      pWidth pPorts ports vFlat vPorts vSecond wFlat wPorts wSecond gHead gSecond
    exact Or.inl ⟨rfl,ports,vSecond,vThird,vFourth,vLowFour,
      p,J,pCanonical,ph,pWidth,pPorts,actualEntry⟩
  · exact Or.inr growing

open Direct196History100 Direct196Nongrowth.IncomingEntryFrontier
open SevenColumn.Certificate SevenColumnProjection Agent124.CodeCert Agent124.Forward

/-- Whole parent first and SAME actual v/h witnesses. The separate sigma1
growing-v alternative is unchanged. -/
def ActualEarlierFlatSevenAt
    (t W : Nat) (w g : Nat → Nat) : Prop :=
  ActualEarlierFlatNoFourAt t W w g ∧
  Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
  ∃ (v : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-4)) v K ∧
    SameIncomingDigits v w K W ∧ 5≤K ∧
    Mem Agent124.FwdW3.fset (wordPrefix (columnSum v K) 3) ∧
    ((K=W ∧ carry (columnSum v K) K=0 ∧
        FlatFiveNineTenNineAt (columnSum v K) K ∧
        FlatSevenActualAt t K v w g) ∨
     (K+1=W ∧ carry (columnSum v K) K=1 ∧
        GrowingFiveNineTenNineAt (columnSum v K) K ∧
        SevenImageOfGrowingZeroAt t K v ∧
        1≤carry (columnSum v K) (K-1)+
          carry (columnSum v K) (K-2) ∧
        carry (columnSum v K) (K-1)=1))

theorem same_supplied_flat_seven
    (t W : Nat) (w g : Nat → Nat) (time : 110≤t)
    (wCanonical : Canonical (orbit 196 (t-3)) w W)
    (gCanonical : Canonical (orbit 196 (t-2)) g W)
    (wFlat : carry (columnSum w W) W=0)
    (wPorts : Predecessor1191Ports (columnSum w W) W)
    (wSecond : columnSum w W 1=9)
    (gHead : columnSum g W 0=11) (gSecond : columnSum g W 1=9)
    (held : ActualEarlierFlatNoFourAt t W w g) :
    ActualEarlierFlatSevenAt t W w g := by
  obtain ⟨_old,known,v,K,vCanonical,vw,vRoom,vKnown,modes⟩ := held
  refine ⟨held,known,v,K,vCanonical,vw,vRoom,vKnown,?_⟩
  rcases modes with flat | growing
  · obtain ⟨width,vFlat,vPorts,previous⟩ := flat
    subst K
    have refined := same_actual_flat_seven t W v w g time
      vCanonical wCanonical gCanonical vFlat vPorts wFlat wPorts
      wSecond gHead gSecond previous
    exact Or.inl ⟨rfl,vFlat,vPorts,refined⟩
  · exact Or.inr growing

theorem same_supplied_k2_1191_zero_flat_seven
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u, u≤t → ¬ Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1)))
    (W : Nat) (e g : Nat → Nat)
    (flat : carry (columnSum d L) L=0)
    (low : ∀ i, i<L → columnSum d L i≤9)
    (incoming : Canonical (orbit 196 (t-2)) g W)
    (growing : carry (columnSum g W) W=1)
    (later : ∀ u, t-2<u → u≤t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K=0)
    (profile : IncomingEntryProfiledRun t L 2 W d e g)
    (prefix1191 : columnSum g W 0=11 ∧ columnSum g W 1=9 ∧
      columnSum g W 2=1) :
    IncomingEntryProfiledRun t L 2 W d e g ∧
    6≤W ∧ W+1=L ∧ SourceGuard (columnSum g W) W ∧
    ∃ w : Nat → Nat,
      Canonical (orbit 196 (t-3)) w W ∧
      SameIncomingDigits w g W W ∧ carry (columnSum w W) W=0 ∧
      Predecessor1191Ports (columnSum w W) W ∧
      (∀ i, 3≤i → i<W →
        AlternatingBefore (columnSum g W) i →
        columnSum g W i≠(if i%2=0 then 1 else 8) →
        DeviationPorts (columnSum w W) (columnSum g W) W i) ∧
      (columnSum g W 3=0 →
        columnSum w W 1=9 ∧ columnSum w W 3=9 ∧
        carry (columnSum w W) 4=1 ∧
        carry (columnSum w W) (W-4)=1 ∧
        carry (columnSum w W) (W-3)=1) ∧
      (∀ c, W=2*c →
        (∀ j, 2≤j → 2*j<W →
          columnSum g W j=(if j%2=0 then 1 else 8)) →
        EvenCenterPorts (columnSum w W) (columnSum g W) W c ∧
        columnSum e L c=2 ∧ columnSum d L c=6) ∧
      (columnSum g W 3=0 → ActualEarlierFiveNineTenNineAt t W w) ∧
      (columnSum g W 3=0 → ActualEarlierFlatReturnAt t W w g) ∧
      (columnSum g W 3=0 → ActualEarlierFlatNoFourAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenAt t W w g) := by
  obtain ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier,flatReturn,noFour⟩ :=
    same_supplied_k2_1191_zero_flat_without_four
      t L d time canonical minimal palindrome W e g flat low incoming
      growing later profile prefix1191
  refine ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier,flatReturn,noFour,?_⟩
  intro atZero
  exact same_supplied_flat_seven t W w g time before incoming preFlat
    initial (zeroThird atZero).1 prefix1191.1 prefix1191.2.1 (noFour atZero)

#print axioms same_flat_one_seven_ports
#print axioms canonical_one_seven_incoming
#print axioms actual_one_seven_incoming
#print axioms same_four_step_actual_outer_entry
#print axioms same_actual_flat_seven
#print axioms same_supplied_flat_seven
#print axioms same_supplied_k2_1191_zero_flat_seven

end Direct196Nongrowth.TwoEntry1191ZeroFlatSeven
