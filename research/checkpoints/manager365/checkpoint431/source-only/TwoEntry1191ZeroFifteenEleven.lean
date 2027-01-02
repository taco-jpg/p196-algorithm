import P196.Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor

/-!
SOURCE_ONLY_UNCOMPILED.
The whole growing16-ancestor result is retained. On its SAME actual
growing-head15 branch, alpha=0 would force beta=1 and A3>=13, but
the genuine preceding growing16 third/fourth cells give A3<=11.
Only the growing-head15 second2 alias is excluded. The flat-H
sibling, second11 branch and all genuine later outlets remain.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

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

def FourteenSixteenSecondElevenAt (u : Nat) : Prop :=
  FourteenSixteenAncestorAt u ∧
    (GrowingFifteenPreviousAt u →
      carry (ActualColumns (u-7)) (ActualWidth (u-7)-1)=1)

theorem same_growing_fifteen_second_eleven
    (u : Nat) (time : 10≤u) (held : GrowingFifteenPreviousAt u) :
    GrowingFifteenPreviousAt u ∧ GrowingSixteenIntoSevenAt u ∧
      carry (ActualColumns (u-7)) (ActualWidth (u-7)-1)=1 := by
  have original := held
  have joined := same_growing_fifteen_actual_ancestor u time held
  have ancestor := joined.2
  have wholeAncestor := ancestor
  let H := ActualColumns (u-7)
  let A := ActualColumns (u-8)
  let B := ActualColumns (u-9)
  let K := ActualWidth (u-7)
  let M := ActualWidth (u-9)
  let alpha := carry H (K-1)
  let beta := carry H (K-2)
  let gamma := carry H (K-3)
  let epsilon := carry B (M-1)
  obtain ⟨hRoom,hAd,_hWidth,_hGrowth,_hMap,_hHead,
    _hSecond,_hOrdTwo,_hThird,_hOrdThree,_hFourth,_hOrdFour,_hFifth,
    _aWidth,_aAd,_aFlat,_aMap,_aHead,_aOrdOne,_aRefOne,
    _aSecond,_aOrdTwo,_aRefTwo,aThird,_aOrdThree,_aRefThree,
    _aOrdFour,aFourth⟩ := held
  change 7≤K at hRoom
  change Admissible K H at hAd
  change A 2=1+10*alpha+4*beta at aThird
  change
    ((alpha=0 ∧ A 3=3+10*beta+4*gamma ∧ carry A (K-4)=gamma) ∨
     (alpha=1 ∧ A 3=2+10*beta+5*gamma ∧ carry A (K-4)+gamma=1))
    at aFourth
  obtain ⟨room,_width,bAd,growing,map,_head,_ordinaryOne,
    _second,_ordinaryTwo,_delayOne,delayTwo,third,active⟩ := ancestor
  change 6≤M at room
  change Admissible M B at bAd
  change carry B M=1 at growing
  change (∀ j, nextColumns B M j=A j) at map
  change extended B M (M-2)+epsilon=4+4*alpha+carry B (M-2)
    at delayTwo
  change
    (A 2=(B 2+epsilon)%10+extended B M (M-2) ∧
      carry B 3=(B 2+epsilon)/10 ∧
      carry B (M-2)=(B 2+carry B (M-3))/10 ∧
      extended B M (M-3)=(B 2+carry B (M-3))%10)
    at third
  change 1≤alpha+beta at active
  have hBits := carry_bounded H K hAd.2.2.1
  have alphaBit : alpha≤1 := hBits (K-1) (by omega)
  have betaBit : beta≤1 := hBits (K-2) (by omega)
  have bBits := carry_bounded B M bAd.2.2.1
  have epsilonBit : epsilon≤1 := bBits (M-1) (by omega)
  have reflectedTwoBit : carry B (M-2)≤1 := bBits (M-2) (by omega)
  have reflectedThreeBit : carry B (M-3)≤1 := bBits (M-3) (by omega)
  have ordinaryThreeBit : carry B 3≤1 := bBits 3 (by omega)
  have coefficientTwo : B 2≤18 := bAd.2.2.1 2 (by omega)

  have alphaOne : alpha=1 := by
    apply Classical.byContradiction
    intro notOne
    have alphaZero : alpha=0 := by omega
    have betaOne : beta=1 := by omega
    have aThirdFive : A 2=5 := by omega
    have aFourthLower : 13≤A 3 := by
      rcases aFourth with zeroMode | oneMode
      · omega
      · omega

    /- Source cell2 determines the actual delayed digit at M-3.
       Source cell3 uses that SAME digit to emit target A3.
       Both cells have source widthM; the target has widthM+1. -/
    have delayedThirdBound : extended B M (M-3)≤2 := by
      have emitted := third.1
      have ordinary := third.2.1
      have reflected := third.2.2.1
      have delayed := third.2.2.2
      omega
    have fourth := actual_grow_cell B M 3 (A 3) bAd (by omega)
      growing (map 3)
    have fourthEmission := fourth.emitted
    have remainderBound : (B 3+carry B 3)%10<10 :=
      Nat.mod_lt _ (by decide)
    have aFourthUpper : A 3≤11 := by omega
    omega
  exact ⟨original,wholeAncestor,alphaOne⟩

theorem same_growing_fourteen_second_eleven
    (u : Nat) (time : 10≤u) (held : FourteenSixteenAncestorAt u) :
    FourteenSixteenSecondElevenAt u := by
  refine ⟨held,?_⟩
  intro supplied
  exact (same_growing_fifteen_second_eleven u time supplied).2.2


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


def SuppliedFifteenElevenAt (t : Nat) : Prop :=
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenSixteenSecondElevenAt (b-3))

theorem same_supplied_fifteen_eleven
    (t : Nat) (time : 110≤t) (previous : SuppliedSixteenAncestorAt t) :
    SuppliedFifteenElevenAt t := by
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 10≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_fourteen_second_eleven (b-3) earlierRoom
    (joined.2.2 growing)

theorem same_supplied_k2_1191_zero_fifteen_eleven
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
    (((((((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t := by
  have whole := same_supplied_k2_1191_zero_sixteen_ancestor
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_fifteen_eleven t time whole.2⟩

end Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven
