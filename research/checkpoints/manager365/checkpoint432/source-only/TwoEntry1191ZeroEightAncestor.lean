import P196.Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven

/-!
SOURCE_ONLY_UNCOMPILED.
The complete alpha=1 result is retained on the SAME original K2 history.
B16 has a genuine flat-head8 predecessor C. The adjacent third/fourth
cells retain both neutral-nine aliases and all actual reflected ports.
In the beta=gamma=0 alias, the SAME fifth cells exclude B4=9.
The flat-H sibling and every other original17 alternative remain.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroEightAncestor

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
open Direct196Nongrowth.TwoEntry1191ZeroFourteenFirst
open Direct196Nongrowth.TwoEntry1191ZeroFourteenTen
open Direct196Nongrowth.TwoEntry1191ZeroFourteenOneSurvivor
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor
open Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private structure FlatCell
    (a lo hi loNext hiNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  emitted : out = (a+lo)%10+(a+hiNext)%10

private theorem actual_flat_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (flat : carry q K=0) (map : nextColumns q K j=out) :
    FlatCell (q j) (carry q j) (carry q (K-j))
      (carry q (j+1)) (carry q (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have emitted := folded_emission_no_overflow q K j room
    admissible.2.2.2.1 flat
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts emitted
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,emitted⟩

private structure GrowCell
    (a lo hi delay loNext hiNext delayNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  delayed : delayNext = (a+hiNext)%10
  emitted : out = (a+lo)%10+delay

private theorem actual_grow_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (growing : carry q K=1) (map : nextColumns q K j=out) :
    GrowCell (q j) (carry q j) (carry q (K-j)) (extended q K (K-j))
      (carry q (j+1)) (carry q (K-(j+1)))
      (extended q K (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have delayed := folded_delay_update q K j room admissible.2.2.2.1
  have emitted := folded_emission_overflow q K j room growing
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts delayed
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,delayed,emitted⟩

private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

private theorem actual_admissible (t : Nat) :
    Admissible (ActualWidth t) (ActualColumns t) := by
  exact CarryHistory.iterPairs_admissible (columnSum SeedDigits 3) 3 t
    (NormalizationBridge.canonical_admissible 196 SeedDigits 3 seed_canonical)

private theorem actual_previous (u : Nat) (positive : 0<u) :
    u=(u-1)+1 ∧
    Admissible (ActualWidth (u-1)) (ActualColumns (u-1)) ∧
    (∀ j : Nat,
      nextColumns (ActualColumns (u-1)) (ActualWidth (u-1)) j=
        ActualColumns u j) ∧
    ActualWidth u=
      nextWidth (ActualColumns (u-1)) (ActualWidth (u-1)) := by
  have clock : u=(u-1)+1 := by omega
  refine ⟨clock,actual_admissible (u-1),?_,?_⟩
  · intro j
    have actual :
        nextColumns (ActualColumns (u-1)) (ActualWidth (u-1)) j=
          ActualColumns ((u-1)+1) j := rfl
    exact actual.trans (congrArg (fun v => ActualColumns v j) clock.symm)
  · have actual :
        ActualWidth ((u-1)+1)=
          nextWidth (ActualColumns (u-1)) (ActualWidth (u-1)) := rfl
    exact (congrArg ActualWidth clock).trans actual

private theorem actual_sixteen_flat_previous
    (r : Nat) (positive : 0<r) (head : ActualHead r=16) :
    Admissible (ActualWidth (r-1)) (ActualColumns (r-1)) ∧
    ActualWidth (r-1)=ActualWidth r ∧ ActualGrowth (r-1)=0 ∧
    (∀ j, nextColumns (ActualColumns (r-1)) (ActualWidth (r-1)) j=
      ActualColumns r j) ∧
    ActualHead (r-1)=8 ∧ carry (ActualColumns (r-1)) 1=0 ∧
    carry (ActualColumns (r-1)) (ActualWidth (r-1)-1)=0 := by
  obtain ⟨_clock,ad,map,widthRaw⟩ := actual_previous r positive
  let q := ActualColumns (r-1)
  let K := ActualWidth (r-1)
  have flat : carry q K=0 := by
    apply Classical.byContradiction
    intro nonzero
    have bit : carry q K≤1 :=
      carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
    have growing : carry q K=1 := by omega
    have zero := actual_grow_cell q K 0 16 ad ad.1 growing
      ((map 0).trans head)
    have initial : carry q 0=0 := rfl
    have terminal : extended q K K=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    have emitted := zero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial] at emitted
    have residue : q 0%10<10 := Nat.mod_lt _ (by decide)
    omega
  have width : K=ActualWidth r := by
    have equal : ActualWidth r=K := by
      simpa only [nextWidth,flat,if_true] using widthRaw
    exact equal.symm
  have zero := actual_flat_cell q K 0 16 ad ad.1 flat
    ((map 0).trans head)
  have initial : carry q 0=0 := rfl
  have ports : q 0=8 ∧ carry q 1=0 ∧ carry q (K-1)=0 := by
    have a := zero.aBound
    have b := zero.hiNextBound
    have ordinary := zero.ordinary
    have reflected := zero.reflected
    have emitted := zero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
      at ordinary reflected emitted
    omega
  exact ⟨ad,width,flat,map,ports.1,ports.2.1,ports.2.2⟩

def EightPredecessorPortsAt (u : Nat) : Prop :=
  let H := ActualColumns (u-7)
  let A := ActualColumns (u-8)
  let B := ActualColumns (u-9)
  let C := ActualColumns (u-10)
  let K := ActualWidth (u-7)
  let M := ActualWidth (u-9)
  let beta := carry H (K-2)
  let gamma := carry H (K-3)
  let epsilon := carry B (M-1)
  let zeta := carry B (M-2)
  let xi := carry B (M-3)
  let eta := carry B (M-4)
  ActualWidth (u-10)=M ∧ Admissible M C ∧ carry C M=0 ∧
  (∀ j, nextColumns C M j=B j) ∧
  C 0=8 ∧ carry C 1=0 ∧ carry C (M-1)=0 ∧
  C 1=4+4*epsilon ∧ carry C 2=0 ∧ carry C (M-2)=epsilon ∧
  B 2=3+4*beta+9*zeta ∧ carry B 3=zeta ∧
  extended B M (M-3)+zeta=3+4*beta+xi ∧
  C 2=1+10*epsilon+2*beta+5*zeta ∧ carry C 3=epsilon ∧
  carry C (M-3)+zeta=1 ∧
  (B 3=(C 3+epsilon)%10+(C 3+carry C (M-4))%10 ∧
    carry C 4=(C 3+epsilon)/10 ∧
    carry C (M-3)=(C 3+carry C (M-4))/10) ∧
  (B 4=(C 4+carry C 4)%10+(C 4+carry C (M-5))%10 ∧
    carry C 5=(C 4+carry C 4)/10 ∧
    carry C (M-4)=(C 4+carry C (M-5))/10) ∧
  ((beta=0 ∧ gamma=0 ∧ zeta=1 ∧ xi=0 ∧ eta=0 ∧
      B 3=9 ∧ carry B 4=1 ∧ extended B M (M-4)=9) ∨
   (beta=0 ∧ gamma=1 ∧ B 3=4+9*xi ∧ carry B 4=xi ∧
      extended B M (M-4)+xi=4+eta) ∨
   (beta=1 ∧ gamma=0 ∧ B 3=5+9*xi ∧ carry B 4=xi ∧
      extended B M (M-4)+xi=5+eta) ∨
   (beta=1 ∧ gamma=1 ∧ zeta=0 ∧ xi=1 ∧ eta=1 ∧
      B 3=9 ∧ carry B 4=0 ∧ extended B M (M-4)=0)) ∧
  (beta=0 → gamma=0 →
    B 4≤8 ∧ carry B 5=0 ∧ A 4=B 4+10 ∧ carry A 5=1 ∧
      H 4=2*B 4+carry A (K-5))

def FourteenEightAncestorAt (u : Nat) : Prop :=
  FourteenSixteenSecondElevenAt u ∧
    (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
      EightPredecessorPortsAt u)

theorem same_growing_fifteen_eight_previous
    (u : Nat) (time : 10≤u) (held : FourteenSixteenSecondElevenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (supplied : GrowingFifteenPreviousAt u) :
    FourteenSixteenSecondElevenAt u ∧ GrowingFifteenPreviousAt u ∧
      EightPredecessorPortsAt u := by
  have original := held
  have oldPorts := supplied
  have ancestor := held.1.2 supplied
  have alphaOne := held.2 supplied
  have history := held.1.1.2 secondOne
  let H := ActualColumns (u-7)
  let A := ActualColumns (u-8)
  let B := ActualColumns (u-9)
  let C := ActualColumns (u-10)
  let Q := ActualColumns (u-6)
  let K := ActualWidth (u-7)
  let M := ActualWidth (u-9)
  let alpha := carry H (K-1)
  let beta := carry H (K-2)
  let gamma := carry H (K-3)
  let delta := carry H (K-4)
  let epsilon := carry B (M-1)
  let zeta := carry B (M-2)
  let xi := carry B (M-3)
  let eta := carry B (M-4)
  change alpha=1 at alphaOne
  obtain ⟨hRoom,hAd,_hWidth,_hGrowth,_hMap,_hHead,
    _hSecond,_hOrdTwo,_hThird,_hOrdThree,_hFourth,_hOrdFour,hFifth,
    _aWidth,aAd,aFlat,aMap,_aHead,_aOrdOne,_aRefOne,
    _aSecond,_aOrdTwo,_aRefTwo,aThird,_aOrdThree,_aRefThree,
    aOrdFour,aFourth⟩ := supplied
  change 7≤K at hRoom
  change Admissible K H at hAd
  change Admissible K A at aAd
  change carry A K=0 at aFlat
  change (∀ j, nextColumns A K j=H j) at aMap
  change A 2=1+10*alpha+4*beta at aThird
  change carry A 4=beta at aOrdFour
  change
    ((alpha=0 ∧ A 3=3+10*beta+4*gamma ∧ carry A (K-4)=gamma) ∨
     (alpha=1 ∧ A 3=2+10*beta+5*gamma ∧ carry A (K-4)+gamma=1))
    at aFourth
  change
    (Q 4+gamma=(H 4+gamma)%10+6+delta ∧
      delta=(H 4+carry H (K-5))/10 ∧
      carry H 5=(H 4+gamma)/10)
    at hFifth
  have aThirdValue : A 2=11+4*beta := by omega
  have aFourthPorts :
      A 3=2+10*beta+5*gamma ∧ carry A (K-4)+gamma=1 := by
    rcases aFourth with first | second
    · omega
    · exact ⟨second.2.1,second.2.2⟩

  obtain ⟨_jRoom,_qWidth,_qAd,_qFlat,_qMap,_qHead,_qSecond,_qThird,
    _qFourth,_qOrdOne,_qOrdTwo,_qOrdThree,_qOrdFour,
    _qRefOne,_qRefTwo,_qRefThree,_qRefFour,qFourthBound,
    _qOrdFive,_pFifth,_hModes⟩ := history
  change Q 4≤9 at qFourthBound

  obtain ⟨room,_width,bAd,bGrowing,bMap,bHead,_bOrdOne,bSecond,
    _bOrdTwo,_bDelayOne,bDelayTwo,bThirdRaw,_active⟩ := ancestor
  change 6≤M at room
  change Admissible M B at bAd
  change carry B M=1 at bGrowing
  change (∀ j, nextColumns B M j=A j) at bMap
  change B 0=16 at bHead
  change B 1=4+4*alpha+9*epsilon at bSecond
  change extended B M (M-2)+epsilon=4+4*alpha+zeta at bDelayTwo
  change
    (A 2=(B 2+epsilon)%10+extended B M (M-2) ∧
      carry B 3=(B 2+epsilon)/10 ∧
      zeta=(B 2+xi)/10 ∧
      extended B M (M-3)=(B 2+xi)%10)
    at bThirdRaw
  have bSecondValue : B 1=8+9*epsilon := by omega
  have hBits := carry_bounded H K hAd.2.2.1
  have betaBit : beta≤1 := hBits (K-2) (by omega)
  have gammaBit : gamma≤1 := hBits (K-3) (by omega)
  have bBits := carry_bounded B M bAd.2.2.1
  have epsilonBit : epsilon≤1 := bBits (M-1) (by omega)
  have zetaBit : zeta≤1 := bBits (M-2) (by omega)
  have xiBit : xi≤1 := bBits (M-3) (by omega)
  have etaBit : eta≤1 := bBits (M-4) (by omega)
  have bTwoBound : B 2≤18 := bAd.2.2.1 2 (by omega)
  have bOrdinaryThree : carry B 3≤1 := bBits 3 (by omega)
  have bThird :
      B 2=3+4*beta+9*zeta ∧ carry B 3=zeta ∧
      extended B M (M-3)+zeta=3+4*beta+xi := by
    have emitted := bThirdRaw.1
    have ordinary := bThirdRaw.2.1
    have reflected := bThirdRaw.2.2.1
    have delayed := bThirdRaw.2.2.2
    omega

  /- C is the genuine incoming row at u-10. Head16 rules out
     its growing mode before the equal-width flat cells are used. -/
  obtain ⟨cAd,cWidth,cFlat,cMap,cHead,cOrdOne,cRefOne⟩ :=
    actual_sixteen_flat_previous (u-9) (by omega) bHead
  have cIndex : (u-9)-1=u-10 := by omega
  rw [cIndex] at cAd cWidth cFlat cMap cHead cOrdOne cRefOne
  change ActualWidth (u-10)=M at cWidth
  change Admissible (ActualWidth (u-10)) C at cAd
  change carry C (ActualWidth (u-10))=0 at cFlat
  change (∀ j, nextColumns C (ActualWidth (u-10)) j=B j) at cMap
  change C 0=8 at cHead
  change carry C 1=0 at cOrdOne
  change carry C (ActualWidth (u-10)-1)=0 at cRefOne
  rw [cWidth] at cAd cFlat cMap cRefOne
  have cOne := actual_flat_cell C M 1 (B 1) cAd (by omega) cFlat (cMap 1)
  have cTwo := actual_flat_cell C M 2 (B 2) cAd (by omega) cFlat (cMap 2)
  have cThree := actual_flat_cell C M 3 (B 3) cAd (by omega) cFlat (cMap 3)
  have cFour := actual_flat_cell C M 4 (B 4) cAd (by omega) cFlat (cMap 4)
  have cSecond :
      C 1=4+4*epsilon ∧ carry C 2=0 ∧ carry C (M-2)=epsilon := by
    have a := cOne.aBound
    have next := cOne.hiNextBound
    have ordinary := cOne.ordinary
    have reflected := cOne.reflected
    have emitted := cOne.emitted
    omega
  have cThird :
      C 2=1+10*epsilon+2*beta+5*zeta ∧ carry C 3=epsilon ∧
      carry C (M-3)+zeta=1 := by
    have a := cTwo.aBound
    have next := cTwo.hiNextBound
    have ordinary := cTwo.ordinary
    have reflected := cTwo.reflected
    have emitted := cTwo.emitted
    omega
  have cFourth :
      B 3=(C 3+epsilon)%10+(C 3+carry C (M-4))%10 ∧
      carry C 4=(C 3+epsilon)/10 ∧
      carry C (M-3)=(C 3+carry C (M-4))/10 := by
    have emitted := cThree.emitted
    have ordinary := cThree.ordinary
    rw [cThird.2.1] at emitted ordinary
    exact ⟨emitted,ordinary,cThree.reflected⟩
  have cFifth :
      B 4=(C 4+carry C 4)%10+(C 4+carry C (M-5))%10 ∧
      carry C 5=(C 4+carry C 4)/10 ∧
      carry C (M-4)=(C 4+carry C (M-5))/10 :=
    ⟨cFour.emitted,cFour.ordinary,cFour.reflected⟩

  /- B cell3 uses the actual reflected digit at M-3;
     its delayed output at M-4 is kept in every case. -/
  have bThree := actual_grow_cell B M 3 (A 3) bAd (by omega)
    bGrowing (bMap 3)
  have bFourthCases :
      ((beta=0 ∧ gamma=0 ∧ zeta=1 ∧ xi=0 ∧ eta=0 ∧
          B 3=9 ∧ carry B 4=1 ∧ extended B M (M-4)=9) ∨
       (beta=0 ∧ gamma=1 ∧ B 3=4+9*xi ∧ carry B 4=xi ∧
          extended B M (M-4)+xi=4+eta) ∨
       (beta=1 ∧ gamma=0 ∧ B 3=5+9*xi ∧ carry B 4=xi ∧
          extended B M (M-4)+xi=5+eta) ∨
       (beta=1 ∧ gamma=1 ∧ zeta=0 ∧ xi=1 ∧ eta=1 ∧
          B 3=9 ∧ carry B 4=0 ∧ extended B M (M-4)=0)) := by
    have a := bThree.aBound
    have next := bThree.hiNextBound
    have ordinary := bThree.ordinary
    have reflected := bThree.reflected
    have delayed := bThree.delayed
    have emitted := bThree.emitted
    by_cases betaZero : beta=0
    · by_cases gammaZero : gamma=0
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
    · by_cases gammaZero : gamma=0
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))

  /- In the ordinary1/reflected0 B3=9 alias, source cell4
     feeds A4, A's actual flat cell4 feeds H4, and the retained
     H growing cell4 feeds Q4. No outlet is assigned freely. -/
  have bFour := actual_grow_cell B M 4 (A 4) bAd (by omega)
    bGrowing (bMap 4)
  have aFour := actual_flat_cell A K 4 (H 4) aAd (by omega) aFlat (aMap 4)
  have lowNineFifth :
      beta=0 → gamma=0 →
        B 4≤8 ∧ carry B 5=0 ∧ A 4=B 4+10 ∧ carry A 5=1 ∧
          H 4=2*B 4+carry A (K-5) := by
    intro betaZero gammaZero
    have lowNine :
        zeta=1 ∧ xi=0 ∧ eta=0 ∧ B 3=9 ∧ carry B 4=1 ∧
          extended B M (M-4)=9 := by
      rcases bFourthCases with first | second | third | fourth
      · exact first.2.2
      · omega
      · omega
      · omega
    have bFifthBound : B 4≤9 := by
      have reflected := bFour.reflected
      omega
    have fifthSmall : B 4≤8 := by
      apply Classical.byContradiction
      intro notSmall
      have nine : B 4=9 := by omega
      have aNine : A 4=9 := by
        have emitted := bFour.emitted
        omega
      have hNine : H 4=9 := by
        have next := aFour.hiNextBound
        have reflected := aFour.reflected
        have emitted := aFour.emitted
        omega
      have emitted := hFifth.1
      omega
    have consequences :
        carry B 5=0 ∧ A 4=B 4+10 ∧ carry A 5=1 ∧
          H 4=2*B 4+carry A (K-5) := by
      have bOrdinary := bFour.ordinary
      have bEmitted := bFour.emitted
      have aOrdinary := aFour.ordinary
      have aReflected := aFour.reflected
      have aEmitted := aFour.emitted
      have aNext := aFour.hiNextBound
      omega
    exact ⟨fifthSmall,consequences⟩
  exact ⟨original,oldPorts,cWidth,cAd,cFlat,cMap,cHead,cOrdOne,cRefOne,
    cSecond.1,cSecond.2.1,cSecond.2.2,bThird.1,bThird.2.1,bThird.2.2,
    cThird.1,cThird.2.1,cThird.2.2,cFourth,cFifth,bFourthCases,lowNineFifth⟩

theorem same_growing_fourteen_eight_ancestor
    (u : Nat) (time : 10≤u) (held : FourteenSixteenSecondElevenAt u) :
    FourteenEightAncestorAt u := by
  refine ⟨held,?_⟩
  intro secondOne supplied
  exact (same_growing_fifteen_eight_previous u time held secondOne supplied).2.2


open P196.Research.Actual196OuterTenReturnSecondColumns
open Direct196Nongrowth.TwoEntry1191ZeroTenOrigins
open Direct196Nongrowth.TwoEntry1191ZeroNinePredecessor
open Direct196Nongrowth.TwoEntry1191ZeroTenReturn
open Direct196Nongrowth.TwoEntry1191ZeroTenFourth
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


def SuppliedEightAncestorAt (t : Nat) : Prop :=
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenEightAncestorAt (b-3))

theorem same_supplied_eight_ancestor
    (t : Nat) (time : 110≤t) (previous : SuppliedFifteenElevenAt t) :
    SuppliedEightAncestorAt t := by
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 10≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_fourteen_eight_ancestor (b-3) earlierRoom
    (joined.2.2 growing)

theorem same_supplied_k2_1191_zero_eight_ancestor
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
    ((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenNoPositiveAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenOriginsAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierNinePredecessorAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFiveStepAt t W w g)
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t := by
  have whole := same_supplied_k2_1191_zero_fifteen_eleven
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_eight_ancestor t time whole.2⟩

end Direct196Nongrowth.TwoEntry1191ZeroEightAncestor
