import P196.Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
import P196.Direct196Nongrowth.ThreeEntryElevenCountZeroNinePredecessor

/-!
SOURCE_ONLY_UNCOMPILED.
The whole preceding same-row record remains first. The actual incoming
flat-head3 alternative of its A7 row contradicts the existing original
actual-head3 second-column cap. The genuine growing-head16 predecessor
retains its own reflected cuts. Its actual third emission excludes
alpha=beta=0; all other modes and the earlier fifth outlet remain.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
open Direct196Nongrowth.TwoEntry1191ZeroFourteenFirst
open Direct196Nongrowth.TwoEntry1191ZeroFourteenTen
open Direct196Nongrowth.TwoEntry1191ZeroFourteenOneSurvivor
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage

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

private theorem actual_representation (t : Nat) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 t) e (ActualWidth t) ∧
      (∀ i, i < ActualWidth t →
        columnSum e (ActualWidth t) i = ActualColumns t i) := by
  exact iterPairs_representation 196 SeedDigits (columnSum SeedDigits 3) 3 t
    seed_canonical (fun _ _ => rfl)

private theorem actual_three_second_upper
    (r : Nat) (time : 1≤r) (room : 3≤ActualWidth r)
    (head : ActualHead r=3) :
    ActualColumns r 1≤12 := by
  obtain ⟨d,canonical,columns⟩ := actual_representation r
  have headThree : columnSum d (ActualWidth r) 0=3 := by
    rw [columns 0 canonical.1]
    exact head
  have bound :=
    Direct196Nongrowth.ThreeEntryElevenCountZeroNinePredecessor.actual_three_second_le_twelve
      r (ActualWidth r) d time canonical room headThree
  rw [columns 1 (by omega)] at bound
  exact bound

def GrowingSixteenIntoSevenAt (u : Nat) : Prop :=
  let H := ActualColumns (u-7)
  let A := ActualColumns (u-8)
  let B := ActualColumns (u-9)
  let K := ActualWidth (u-7)
  let M := ActualWidth (u-9)
  let alpha := carry H (K-1)
  let beta := carry H (K-2)
  let epsilon := carry B (M-1)
  6≤M ∧ M+1=K ∧ Admissible M B ∧ carry B M=1 ∧
  (∀ j, nextColumns B M j=A j) ∧
  B 0=16 ∧ carry B 1=1 ∧
  B 1=4+4*alpha+9*epsilon ∧ carry B 2=epsilon ∧
  extended B M (M-1)=6+epsilon ∧
  extended B M (M-2)+epsilon=4+4*alpha+carry B (M-2) ∧
  (A 2=(B 2+epsilon)%10+extended B M (M-2) ∧
    carry B 3=(B 2+epsilon)/10 ∧
    carry B (M-2)=(B 2+carry B (M-3))/10 ∧
    extended B M (M-3)=(B 2+carry B (M-3))%10) ∧
  1≤alpha+beta

def FourteenSixteenAncestorAt (u : Nat) : Prop :=
  FourteenSixteenImageAt u ∧
    (GrowingFifteenPreviousAt u → GrowingSixteenIntoSevenAt u)

theorem same_growing_fifteen_actual_ancestor
    (u : Nat) (time : 10≤u) (held : GrowingFifteenPreviousAt u) :
    GrowingFifteenPreviousAt u ∧ GrowingSixteenIntoSevenAt u := by
  have original := held
  let H := ActualColumns (u-7)
  let A := ActualColumns (u-8)
  let B := ActualColumns (u-9)
  let K := ActualWidth (u-7)
  let M := ActualWidth (u-9)
  let alpha := carry H (K-1)
  let beta := carry H (K-2)
  let epsilon := carry B (M-1)
  obtain ⟨hRoom,hAd,_hWidth,_hGrowth,_hMap,_hHead,
    _hSecond,_hOrdTwo,_hThird,_hOrdThree,_hFourth,_hOrdFour,_hFifth,
    aWidth,_aAd,_aFlat,_aMap,aHead,_aOrdOne,_aRefOne,
    aSecond,_aOrdTwo,_aRefTwo,aThird,_aOrdThree,_aRefThree,
    _aOrdFour,_aFourth⟩ := held
  change 7≤K at hRoom
  change Admissible K H at hAd
  change ActualWidth (u-8)=K at aWidth
  change A 0=7 at aHead
  change A 1=11+4*alpha at aSecond
  change A 2=1+10*alpha+4*beta at aThird
  have hBits := carry_bounded H K hAd.2.2.1
  have alphaBit : alpha≤1 := hBits (K-1) (by omega)
  have betaBit : beta≤1 := hBits (K-2) (by omega)

  /- The incoming row is the actual row at u-9, not a new witness. -/
  obtain ⟨_clock,bAd,bMap,bWidthRaw⟩ := actual_previous (u-8) (by omega)
  have previousIndex : (u-8)-1=u-9 := by omega
  rw [previousIndex] at bAd bMap bWidthRaw
  change Admissible M B at bAd
  change (∀ j, nextColumns B M j=A j) at bMap
  change ActualWidth (u-8)=nextWidth B M at bWidthRaw
  rw [aWidth] at bWidthRaw
  have bInitial : carry B 0=0 := rfl
  have bBits := carry_bounded B M bAd.2.2.1

  /- A flat incoming row would be actual head3/second15-or17.
     The original public actual-head3 cap applies after bounded
     canonical-to-ActualColumns transport, with u-9 positive. -/
  have nonflat : carry B M≠0 := by
    intro flat
    have width : M=K := by
      have equal : K=M := by
        simpa only [nextWidth,flat,if_true] using bWidthRaw
      exact equal.symm
    have zero := actual_flat_cell B M 0 7 bAd bAd.1 flat
      ((bMap 0).trans aHead)
    have headPorts : B 0=3 ∧ carry B 1=0 ∧ carry B (M-1)=1 := by
      have a := zero.aBound
      have next := zero.hiNextBound
      have ordinary := zero.ordinary
      have reflected := zero.reflected
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,bInitial]
        at ordinary reflected emitted
      omega
    have one := actual_flat_cell B M 1 (11+4*alpha) bAd (by omega) flat
      ((bMap 1).trans aSecond)
    have secondValue : B 1=15+2*alpha := by
      have a := one.aBound
      have next := one.hiNextBound
      have ordinary := one.ordinary
      have reflected := one.reflected
      have emitted := one.emitted
      rw [headPorts.2.1] at ordinary emitted
      rw [headPorts.2.2] at reflected
      omega
    have actualBound := actual_three_second_upper (u-9) (by omega)
      (show 3≤ActualWidth (u-9) by change 3≤M; omega)
      (show ActualHead (u-9)=3 from headPorts.1)
    change B 1≤12 at actualBound
    omega

  have growing : carry B M=1 := by
    have bit := bBits M (Nat.le_refl M)
    omega
  have width : M+1=K := by
    have equal : K=M+1 := by
      simpa only [nextWidth,nonflat,if_false] using bWidthRaw
    exact equal.symm
  have room : 6≤M := by omega
  have zero := actual_grow_cell B M 0 7 bAd bAd.1 growing
    ((bMap 0).trans aHead)
  have one := actual_grow_cell B M 1 (11+4*alpha) bAd (by omega) growing
    ((bMap 1).trans aSecond)
  have two := actual_grow_cell B M 2 (A 2) bAd (by omega) growing
    (bMap 2)
  have terminal : extended B M M=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,growing]
  have headPorts :
      B 0=16 ∧ carry B 1=1 ∧ extended B M (M-1)=6+epsilon := by
    have a := zero.aBound
    have next := zero.hiNextBound
    have ordinary := zero.ordinary
    have reflected := zero.reflected
    have delayed := zero.delayed
    have emitted := zero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,bInitial]
      at ordinary reflected delayed emitted
    omega
  have epsilonBit : epsilon≤1 := one.hiBound
  have secondPorts :
      B 1=4+4*alpha+9*epsilon ∧ carry B 2=epsilon ∧
      extended B M (M-2)+epsilon=4+4*alpha+carry B (M-2) := by
    have a := one.aBound
    have inlet := one.hiBound
    have next := one.hiNextBound
    have ordinary := one.ordinary
    have reflected := one.reflected
    have delayed := one.delayed
    have emitted := one.emitted
    omega
  have thirdCell :
      A 2=(B 2+epsilon)%10+extended B M (M-2) ∧
      carry B 3=(B 2+epsilon)/10 ∧
      carry B (M-2)=(B 2+carry B (M-3))/10 ∧
      extended B M (M-3)=(B 2+carry B (M-3))%10 := by
    have ordinary := two.ordinary
    have emitted := two.emitted
    rw [secondPorts.2.1] at ordinary emitted
    exact ⟨emitted,ordinary,two.reflected,two.delayed⟩
  have active : 1≤alpha+beta := by
    apply Classical.byContradiction
    intro absent
    have alphaZero : alpha=0 := by omega
    have betaZero : beta=0 := by omega
    have targetOne : A 2=1 := by omega
    have delayLower : 3≤extended B M (M-2) := by
      have delayEquation := secondPorts.2.2
      omega
    have emitted := thirdCell.1
    omega
  exact ⟨original,room,width,bAd,growing,bMap,headPorts.1,
    headPorts.2.1,secondPorts.1,secondPorts.2.1,
    headPorts.2.2,secondPorts.2.2,thirdCell,active⟩

theorem same_growing_fourteen_sixteen_ancestor
    (u : Nat) (time : 10≤u) (held : FourteenSixteenImageAt u) :
    FourteenSixteenAncestorAt u := by
  refine ⟨held,?_⟩
  intro supplied
  exact (same_growing_fifteen_actual_ancestor u time supplied).2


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


def SuppliedSixteenAncestorAt (t : Nat) : Prop :=
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenSixteenAncestorAt (b-3))

theorem same_supplied_sixteen_ancestor
    (t : Nat) (time : 110≤t) (previous : SuppliedFourteenSixteenImageAt t) :
    SuppliedSixteenAncestorAt t := by
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 10≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_fourteen_sixteen_ancestor (b-3) earlierRoom
    (joined.2.2 growing)

theorem same_supplied_k2_1191_zero_sixteen_ancestor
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
    ((((((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t := by
  have whole := same_supplied_k2_1191_zero_fourteen_sixteen_image
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_sixteen_ancestor t time whole.2⟩

end Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor
