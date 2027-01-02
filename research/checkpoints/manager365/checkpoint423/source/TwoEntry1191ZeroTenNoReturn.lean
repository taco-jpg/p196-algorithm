import P196.Direct196Nongrowth.TwoEntry1191ZeroTenReturn

/-!
SOURCE_ONLY_UNCOMPILED.
This consumer retains the SAME actual return and its fourth-cell target.
Every reflected third cut is joined to the adjacent fourth-cell inlet.
No return selector, width premise, free carry, prefix lookup or first-ever
occurrence premise is introduced.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroTenFourth

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open P196.Research.Actual196OuterTenReturnSecondColumns
open Direct196Nongrowth.TwoEntry1191ZeroTenReturn
open Direct196Nongrowth.TwoEntry1191ZeroTenLate
open Direct196Nongrowth.TwoEntry1191ZeroFlatSeven

open Direct196History100 Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntry1191Deviation
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.TwoEntry1191ZeroGrowingImage
open Direct196Nongrowth.TwoEntry1191ZeroPairExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFlatReturn
open Direct196Nongrowth.TwoEntry1191ZeroFlatOneExcluded
open SevenColumn.Certificate SevenColumnProjection Agent124.CodeCert Agent124.Forward

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 4000000

/- The following six private suppliers are literal original declarations.
   Their original proofs are not rerun by source construction. -/
private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

private theorem actual_admissible (t : Nat) :
    Admissible (ActualWidth t) (ActualColumns t) := by
  exact CarryHistory.iterPairs_admissible (columnSum SeedDigits 3) 3 t
    (NormalizationBridge.canonical_admissible 196 SeedDigits 3 seed_canonical)

private theorem actual_ten_time_positive (t : Nat)
    (head : ActualHead t=10) : 0<t := by
  by_cases zero : t=0
  · subst t
    change (7 : Nat)=10 at head
    omega
  · exact Nat.pos_of_ne_zero zero

private theorem actual_third_room (t : Nat) (positive : 0<t) :
    2<ActualWidth t := by
  have initial := NormalizationBridge.canonical_admissible
    196 SeedDigits 3 seed_canonical
  have bound := DecimalWidthGrowth.width_lower_bound
    (columnSum SeedDigits 3) 3 t initial
  change t+4*3≤4*ActualWidth t+4 at bound
  omega

private theorem width_nongrowing (t : Nat) (hg : ActualGrowth t = 0) :
    ActualWidth (t+1) = ActualWidth t := by
  change nextWidth (ActualColumns t) (ActualWidth t) = ActualWidth t
  change carry (ActualColumns t) (ActualWidth t) = 0 at hg
  simp only [nextWidth, hg, if_true]

private theorem width_growing (t : Nat) (hg : ActualGrowth t = 1) :
    ActualWidth (t+1) = ActualWidth t + 1 := by
  change nextWidth (ActualColumns t) (ActualWidth t) = ActualWidth t + 1
  change carry (ActualColumns t) (ActualWidth t) = 1 at hg
  simp only [nextWidth, hg, Nat.one_ne_zero, if_false]

/-- The exact three flat fourth cells, with their adjacent genuine
reflected cuts, force the first fourth coefficient to be at least17. -/
private theorem scalar_three_flat_fourth
    (x y z u low a b c : Nat)
    (xBound : x≤18) (yBound : y≤18) (zBound : z≤18)
    (lowBit : low≤1) (aBit : a≤1) (bBit : b≤1) (cBit : c≤1)
    (xJoin : (x+a)/10=1) (yJoin : (y+b)/10=1)
    (zJoin : (z+c)/10=1)
    (xy : y=(x+low)%10+(x+a)%10)
    (yz : z=(y+1)%10+(y+b)%10)
    (zu : u=z%10+(z+c)%10)
    (target : u=6 ∨ u=15) : 17≤x := by
  have zCases : z=13 ∨ z=17 := by
    rcases target with atSix | atFifteen <;> omega
  have yCases : y=16 ∨ y=18 := by
    rcases zCases with atThirteen | atSeventeen <;> omega
  omega

/-- A returned6/1 profile cannot also have the SAME fourth coefficient6
or15. Source widths3 and4 are excluded from its own physical symmetry
before any index3 cell is accessed. Both genuine center parities remain
inside the original actual admissibility records. -/
theorem same_return_ten_seven_fourth_impossible
    (s : Nat) (whole : ReturnedTenSixOneAt s)
    (fourth : ActualColumns (s+4) 3=6 ∨
      ActualColumns (s+4) 3=15) : False := by
  obtain ⟨edge,_transition,_endSix,_endOne,_xSecond,_ySecond,_zSecond,
    _yThird,_zThird,_xReflectedSecond,_yReflectedSecond,_zReflectedSecond,
    xReflectedThird,yReflectedThird,zReflectedThird,
    _sourceLow,_xLowTwo,_yLowTwo,_zLowTwo,
    _xLowThree,yLowThree,zLowThree,sourceSecond,sourceThird⟩ := whole
  obtain ⟨sourceHead,_xHead,_yHead,_zHead,_endHead,
    growing,xFlat,yFlat,zFlat,_endWidth⟩ := edge
  let U := ActualColumns s
  let X := ActualColumns (s+1)
  let Y := ActualColumns (s+2)
  let Z := ActualColumns (s+3)
  let F := ActualColumns (s+4)
  let K := ActualWidth s
  let NX := ActualWidth (s+1)
  let NY := ActualWidth (s+2)
  let NZ := ActualWidth (s+3)
  let NF := ActualWidth (s+4)
  have uAd : Admissible K U := actual_admissible s
  have xAd : Admissible NX X := actual_admissible (s+1)
  have yAd : Admissible NY Y := actual_admissible (s+2)
  have zAd : Admissible NZ Z := actual_admissible (s+3)
  have fAd : Admissible NF F := actual_admissible (s+4)
  have sourcePositive : 0<s := actual_ten_time_positive s sourceHead
  have thirdRoom : 2<K := actual_third_room s sourcePositive
  have sourceThirdCases : U 2=5 ∨ U 2=14 ∨ U 2=9 := by
    rcases sourceThird with ⟨normal,_xNine⟩ | ⟨_atFour,atNine,_cutOne,_xFourteen⟩
    · rcases normal with atFive | atFourteen
      · exact Or.inl atFive
      · exact Or.inr (Or.inl atFourteen)
    · exact Or.inr (Or.inr atNine)
  have sourceRoom : 5≤K := by
    have mirror := uAd.2.2.2.1 2 thirdRoom
    have head : U 0=10 := sourceHead
    change U 1=4 ∨ U 1=13 at sourceSecond
    by_cases widthThree : K=3
    · have sameIndex : K-1-2=0 := by omega
      rw [sameIndex,head] at mirror
      omega
    · by_cases widthFour : K=4
      · have sameIndex : K-1-2=1 := by omega
        rw [sameIndex] at mirror
        omega
      · omega
  have xWidth : NX=K+1 := width_growing s growing
  have yWidth : NY=NX := width_nongrowing (s+1) xFlat
  have zWidth : NZ=NY := width_nongrowing (s+2) yFlat
  have fWidth : NF=NZ := width_nongrowing (s+3) zFlat
  have uFourthRoom : 3<K := by omega
  have xFourthRoom : 3<NX := by omega
  have yFourthRoom : 3<NY := by omega
  have zFourthRoom : 3<NZ := by omega
  have fFourthRoom : 3<NF := by omega

  /- For index3, the reflected OUTLET is width-3 (the retained
     third-cell cut), and the adjacent INLET is width-1-3. -/
  let uThirdCut := carry U (K-1-2)
  let xFourthCut := carry X (NX-1-3)
  let yFourthCut := carry Y (NY-1-3)
  let zFourthCut := carry Z (NZ-1-3)
  have uThirdBit : uThirdCut≤1 :=
    carry_bounded U K uAd.2.2.1 (K-1-2) (by omega)
  have xFourthBit : xFourthCut≤1 :=
    carry_bounded X NX xAd.2.2.1 (NX-1-3) (by omega)
  have yFourthBit : yFourthCut≤1 :=
    carry_bounded Y NY yAd.2.2.1 (NY-1-3) (by omega)
  have zFourthBit : zFourthCut≤1 :=
    carry_bounded Z NZ zAd.2.2.1 (NZ-1-3) (by omega)
  have xLowBit : carry X 3≤1 :=
    carry_bounded X NX xAd.2.2.1 3 (by omega)
  change carry X (NX-1-2)=1 at xReflectedThird
  change carry Y (NY-1-2)=1 at yReflectedThird
  change carry Z (NZ-1-2)=1 at zReflectedThird
  change carry Y 3=1 at yLowThree
  change carry Z 3=0 at zLowThree
  have xAdjacent : (X 3+xFourthCut)/10=1 := by
    have step := (folded_carry_transition X NX 3 xFourthRoom
      xAd.2.2.2.1).2
    have index : NX-3=NX-1-2 := by omega
    rw [index,xReflectedThird] at step
    exact step.symm
  have yAdjacent : (Y 3+yFourthCut)/10=1 := by
    have step := (folded_carry_transition Y NY 3 yFourthRoom
      yAd.2.2.2.1).2
    have index : NY-3=NY-1-2 := by omega
    rw [index,yReflectedThird] at step
    exact step.symm
  have zAdjacent : (Z 3+zFourthCut)/10=1 := by
    have step := (folded_carry_transition Z NZ 3 zFourthRoom
      zAd.2.2.2.1).2
    have index : NZ-3=NZ-1-2 := by omega
    rw [index,zReflectedThird] at step
    exact step.symm

  have xy : Y 3=(X 3+carry X 3)%10+(X 3+xFourthCut)%10 := by
    change nextColumns X NX 3=_
    exact folded_emission_no_overflow X NX 3 xFourthRoom
      xAd.2.2.2.1 xFlat
  have yz : Z 3=(Y 3+1)%10+(Y 3+yFourthCut)%10 := by
    have row := folded_emission_no_overflow Y NY 3 yFourthRoom
      yAd.2.2.2.1 yFlat
    rw [yLowThree] at row
    exact row
  have zf : F 3=Z 3%10+(Z 3+zFourthCut)%10 := by
    have row := folded_emission_no_overflow Z NZ 3 zFourthRoom
      zAd.2.2.2.1 zFlat
    rw [zLowThree,Nat.add_zero] at row
    exact row
  have lower : 17≤X 3 := scalar_three_flat_fourth
    (X 3) (Y 3) (Z 3) (F 3) (carry X 3)
    xFourthCut yFourthCut zFourthCut
    (xAd.2.2.1 3 xFourthRoom) (yAd.2.2.1 3 yFourthRoom)
    (zAd.2.2.1 3 zFourthRoom)
    xLowBit xFourthBit yFourthBit zFourthBit
    xAdjacent yAdjacent zAdjacent xy yz zf fourth

  /- The growing index3 cell delays the SAME source index2 digit.
     Its inlet is uThirdCut, not a freely selected fourth cut. -/
  have delayed : extended U K (K-3)=(U 2+uThirdCut)%10 := by
    exact folded_delay_update U K 2 thirdRoom uAd.2.2.2.1
  have ux : X 3=(U 3+carry U 3)%10+(U 2+uThirdCut)%10 := by
    change nextColumns U K 3=_
    rw [folded_emission_overflow U K 3 uFourthRoom growing,delayed]
  have firstDigit : (U 3+carry U 3)%10≤9 := by omega
  have upperCases :
      (U 2=5 ∧ X 3≤15) ∨
      (U 2=14 ∧ X 3≤14) ∨
      (U 2=9 ∧ uThirdCut=1 ∧ X 3≤9) := by
    rcases sourceThird with ⟨normal,_xNine⟩ |
      ⟨_atFour,atNine,cutOne,_xFourteen⟩
    · change U 2=5 ∨ U 2=14 at normal
      rcases normal with atFive | atFourteen
      · exact Or.inl ⟨atFive,by omega⟩
      · exact Or.inr (Or.inl ⟨atFourteen,by omega⟩)
    · change U 2=9 at atNine
      change uThirdCut=1 at cutOne
      exact Or.inr (Or.inr ⟨atNine,cutOne,by omega⟩)
  have _terminalBound := fAd.2.2.1 3 fFourthRoom
  omega

/-- The contradiction applies to any supplied genuine selected trace.
It does not select a new r/count or assert first-ever head10. -/
theorem same_supplied_ten_seven_no_positive
    (t J r count : Nat) (p : Nat → Nat)
    (whole : TenSevenTraceAt t J p)
    (clock : t-6=r+4*count)
    (edges : ∀ j,j<count → FourStepTenReturn (r+4*j)) :
    TenSevenTraceAt t J p ∧ ¬0<count := by
  refine ⟨whole,?_⟩
  intro positive
  obtain ⟨ports,_width,columns,_history,_steps,_selection⟩ := whole
  have room : 4≤J := ports.1.1
  have endpoint :
      (ActualColumns (t-6) 1=6 ∧ ActualColumns (t-6) 2=1) ∨
      (ActualColumns (t-6) 1=6 ∧ ActualColumns (t-6) 2=10) ∨
      (ActualColumns (t-6) 1=15 ∧ ActualColumns (t-6) 2=1) := by
    rw [columns 1 (by omega),columns 2 (by omega)]
    exact ports.2.2.2
  have finalFourth :
      ActualColumns (t-6) 3=6 ∨ ActualColumns (t-6) 3=15 := by
    obtain ⟨_sourceRoom,_endCarry,_head,_firstCarry,_second,_secondCarry,
      _third,_thirdCarry,value,_fourthCarry,_firstBit,_secondBit,bit⟩ := ports.1
    rw [columns 3 (by omega)]
    omega
  have lastIndex : count-1<count := by omega
  have lastClock : (r+4*(count-1))+4=t-6 := by omega
  have last := same_actual_ten_seven_return
    (r+4*(count-1)) (edges (count-1) lastIndex)
    (by simpa only [lastClock] using endpoint)
  exact same_return_ten_seven_fourth_impossible
    (r+4*(count-1)) last (by simpa only [lastClock] using finalFourth)


/-- The original trace remains first. Every supplied r/count with its
actual edge family is subject to the positive-return contradiction.
No fresh entry witness and no first-ever assertion is introduced. -/
def TenSevenNoPositiveTraceAt (t J : Nat) (p : Nat → Nat) : Prop :=
  TenSevenTraceAt t J p ∧
  ∀ r count : Nat,
    t-6=r+4*count →
    (∀ j,j<count → FourStepTenReturn (r+4*j)) →
    ¬0<count

theorem same_ten_seven_no_positive_trace
    (t J : Nat) (p : Nat → Nat) (held : TenSevenTraceAt t J p) :
    TenSevenNoPositiveTraceAt t J p := by
  refine ⟨held,?_⟩
  intro r count clock edges
  exact (same_supplied_ten_seven_no_positive
    t J r count p held clock edges).2

def FlatSevenNoPositiveAt
    (t K : Nat) (v w g : Nat → Nat) : Prop :=
  FlatSevenReturnAt t K v w g ∧
  ∃ (h : Nat → Nat) (H : Nat),
    Canonical (orbit 196 (t-5)) h H ∧
    SameIncomingDigits h v H K ∧ 5≤H ∧
    ((H=K ∧ OneSevenPorts (columnSum h H) H ∧
        columnSum v K 1=14 ∧ columnSum v K 2=14 ∧
        columnSum v K 3=14 ∧ carry (columnSum v K) 4=1 ∧
        ∃ (p : Nat → Nat) (J : Nat),
          Canonical (orbit 196 (t-6)) p J ∧
          SameIncomingDigits p h J H ∧ H=J+1 ∧
          TenSevenNoPositiveTraceAt t J p ∧
          Direct196Nongrowth.FirstHitIncomingElevenTemporal.OuterElevenEntry (t-2) ∧
          ActualColumns (t-5) 1=7 ∧ ActualColumns (t-4) 1=14 ∧
          ActualColumns (t-3) 1=9 ∧ ActualColumns (t-2) 1=9) ∨
     GrowingFlatZeroReturnAt
       (columnSum h H) (columnSum v K) (columnSum w K) (columnSum g K) H K)

theorem same_flat_seven_no_positive
    (t K : Nat) (v w g : Nat → Nat)
    (held : FlatSevenReturnAt t K v w g) :
    FlatSevenNoPositiveAt t K v w g := by
  obtain ⟨_old,h,H,hCanonical,hv,hRoom,modes⟩ := held
  refine ⟨held,h,H,hCanonical,hv,hRoom,?_⟩
  rcases modes with flat | growing
  · obtain ⟨width,hPorts,vSecond,vThird,vFourth,vLowFour,
      p,J,pCanonical,ph,pWidth,trace,entry,hSeven,vFourteen,wNine,gNine⟩ := flat
    exact Or.inl ⟨width,hPorts,vSecond,vThird,vFourth,vLowFour,
      p,J,pCanonical,ph,pWidth,same_ten_seven_no_positive_trace t J p trace,
      entry,hSeven,vFourteen,wNine,gNine⟩
  · exact Or.inr growing

def ActualEarlierFlatSevenNoPositiveAt
    (t W : Nat) (w g : Nat → Nat) : Prop :=
  ActualEarlierFlatSevenReturnAt t W w g ∧
  Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
  ∃ (v : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-4)) v K ∧
    SameIncomingDigits v w K W ∧ 5≤K ∧
    Mem Agent124.FwdW3.fset (wordPrefix (columnSum v K) 3) ∧
    ((K=W ∧ carry (columnSum v K) K=0 ∧
        FlatFiveNineTenNineAt (columnSum v K) K ∧
        FlatSevenNoPositiveAt t K v w g) ∨
     (K+1=W ∧ carry (columnSum v K) K=1 ∧
        GrowingFiveNineTenNineAt (columnSum v K) K ∧
        SevenImageOfGrowingZeroAt t K v ∧
        1≤carry (columnSum v K) (K-1)+
          carry (columnSum v K) (K-2) ∧
        carry (columnSum v K) (K-1)=1))

theorem same_supplied_flat_seven_no_positive
    (t W : Nat) (w g : Nat → Nat)
    (held : ActualEarlierFlatSevenReturnAt t W w g) :
    ActualEarlierFlatSevenNoPositiveAt t W w g := by
  obtain ⟨_old,known,v,K,vCanonical,vw,vRoom,vKnown,modes⟩ := held
  refine ⟨held,known,v,K,vCanonical,vw,vRoom,vKnown,?_⟩
  rcases modes with flat | growing
  · obtain ⟨width,vFlat,ports,previous⟩ := flat
    exact Or.inl ⟨width,vFlat,ports,
      same_flat_seven_no_positive t K v w g previous⟩
  · exact Or.inr growing

theorem same_supplied_k2_1191_zero_ten_fourth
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
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenLateAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenReturnAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenNoPositiveAt t W w g) := by
  obtain ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier,flatReturn,noFour,seven,late,returned⟩ :=
    same_supplied_k2_1191_zero_ten_return
      t L d time canonical minimal palindrome W e g flat low incoming
      growing later profile prefix1191
  refine ⟨whole,wide,width,guarded,w,before,edge,preFlat,initial,
    departures,zeroThird,centers,earlier,flatReturn,noFour,seven,late,returned,?_⟩
  intro atZero
  exact same_supplied_flat_seven_no_positive t W w g (returned atZero)

#print axioms same_return_ten_seven_fourth_impossible
#print axioms same_supplied_ten_seven_no_positive
#print axioms same_ten_seven_no_positive_trace
#print axioms same_flat_seven_no_positive
#print axioms same_supplied_flat_seven_no_positive
#print axioms same_supplied_k2_1191_zero_ten_fourth

end Direct196Nongrowth.TwoEntry1191ZeroTenFourth
