import P196.Direct196Nongrowth.TwoEntry1191ZeroEightAncestor

/-!
SOURCE_ONLY_UNCOMPILED.
On the SAME epsilon=0 branch, actual flat predecessors of C8/4 are
D4/2 and E2/1. E's genuine third bound first rejects its growing
head11 predecessor. The resulting actual F1/0 and growing G10/9
fourth cells exclude zeta=1. All sibling branches remain literal.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroEightZero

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

open Direct196Nongrowth.TwoEntry1191ZeroEightAncestor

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

def EightZeroPortsAt (u : Nat) : Prop :=
  let H := ActualColumns (u-7)
  let B := ActualColumns (u-9)
  let C := ActualColumns (u-10)
  let D := ActualColumns (u-11)
  let E := ActualColumns (u-12)
  let F := ActualColumns (u-13)
  let G := ActualColumns (u-14)
  let K := ActualWidth (u-7)
  let M := ActualWidth (u-9)
  let J := ActualWidth (u-14)
  let beta := carry H (K-2)
  let gamma := carry H (K-3)
  let xi := carry B (M-3)
  6≤M ∧ carry B (M-2)=0 ∧
  ActualWidth (u-11)=M ∧ Admissible M D ∧ carry D M=0 ∧
  (∀ j, nextColumns D M j=C j) ∧
  D 0=4 ∧ D 1=2 ∧ carry D 1=0 ∧ carry D 2=0 ∧
  carry D (M-1)=0 ∧ carry D (M-2)=0 ∧
  D 2=beta ∧ carry D 3=0 ∧ carry D (M-3)=1 ∧
  ActualWidth (u-12)=M ∧ Admissible M E ∧ carry E M=0 ∧
  (∀ j, nextColumns E M j=D j) ∧
  E 0=2 ∧ E 1=1 ∧ carry E 1=0 ∧ carry E 2=0 ∧
  carry E (M-1)=0 ∧ carry E (M-2)=0 ∧
  E 2=0 ∧ carry E 3=0 ∧ carry E (M-3)=beta ∧
  ActualWidth (u-13)=M ∧ Admissible M F ∧ carry F M=0 ∧
  (∀ j, nextColumns F M j=E j) ∧
  F 0=1 ∧ F 1=0 ∧ carry F 1=0 ∧ carry F 2=0 ∧
  carry F (M-1)=0 ∧ carry F (M-2)=1 ∧
  F 2=10 ∧ carry F 3=1 ∧ carry F (M-3)=0 ∧
  5≤J ∧ J+1=M ∧ Admissible J G ∧ carry G J=1 ∧
  (∀ j, nextColumns G J j=F j) ∧
  G 0=10 ∧ G 1=9 ∧ carry G 1=1 ∧ carry G 2=1 ∧
  carry G (J-1)=0 ∧ carry G (J-2)=0 ∧
  G 2=0 ∧ carry G 3=0 ∧
  extended G J (J-3)=carry G (J-3) ∧
  F 3=G 3%10+carry G (J-3) ∧ F 3≤10 ∧
  (C 3=D 3%10+(D 3+carry D (M-4))%10 ∧
    carry D 4=D 3/10 ∧
    carry D (M-3)=(D 3+carry D (M-4))/10) ∧
  (D 3=E 3%10+(E 3+carry E (M-4))%10 ∧
    carry E 4=E 3/10 ∧
    carry E (M-3)=(E 3+carry E (M-4))/10) ∧
  (E 3=(F 3+1)%10+(F 3+carry F (M-4))%10 ∧
    carry F 4=(F 3+1)/10 ∧
    carry F (M-3)=(F 3+carry F (M-4))/10) ∧
  (beta=0 → gamma=1 ∧ C 3=12+4*xi ∧ D 3=16+2*xi ∧
    E 3=8+xi ∧
    ((xi=0 ∧ F 3=3 ∧ carry F 4=0 ∧ carry F (M-4)=1) ∨
     (xi=1 ∧ (F 3=4 ∨ F 3=9) ∧ carry F (M-4)=0))) ∧
  (gamma=0 → beta=1 ∧ xi=0 ∧ C 3=12 ∧ D 3=16 ∧
    E 3=18 ∧ F 3=8 ∧ carry F 4=0 ∧ carry F (M-4)=1)

def FourteenEightZeroAt (u : Nat) : Prop :=
  FourteenEightAncestorAt u ∧
    (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
      carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
        EightZeroPortsAt u)

theorem same_growing_fifteen_eight_zero
    (u : Nat) (time : 14≤u) (held : FourteenEightAncestorAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (supplied : GrowingFifteenPreviousAt u)
    (epsilonZero :
      carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0) :
    FourteenEightAncestorAt u ∧ GrowingFifteenPreviousAt u ∧
      EightZeroPortsAt u := by
  have original := held
  have oldPorts := supplied
  have ancestor := held.1.1.2 supplied
  have ports := held.2 secondOne supplied
  let H := ActualColumns (u-7)
  let B := ActualColumns (u-9)
  let C := ActualColumns (u-10)
  let D := ActualColumns (u-11)
  let E := ActualColumns (u-12)
  let F := ActualColumns (u-13)
  let G := ActualColumns (u-14)
  let K := ActualWidth (u-7)
  let M := ActualWidth (u-9)
  let J := ActualWidth (u-14)
  let beta := carry H (K-2)
  let gamma := carry H (K-3)
  let epsilon := carry B (M-1)
  let zeta := carry B (M-2)
  let xi := carry B (M-3)
  let eta := carry B (M-4)
  change epsilon=0 at epsilonZero
  have room : 6≤M := ancestor.1
  have bAd : Admissible M B := ancestor.2.2.1
  have hAd : Admissible K H := supplied.2.1
  have betaBit : beta≤1 :=
    carry_bounded H K hAd.2.2.1 (K-2) (by omega)
  have gammaBit : gamma≤1 :=
    carry_bounded H K hAd.2.2.1 (K-3) (by omega)
  have zetaBit : zeta≤1 :=
    carry_bounded B M bAd.2.2.1 (M-2) (by omega)
  have xiBit : xi≤1 :=
    carry_bounded B M bAd.2.2.1 (M-3) (by omega)
  obtain ⟨cWidth,cAd,cFlat,cMap,cHead,_cOrdOne,_cRefOne,
    cSecond,_cOrdTwo,_cRefTwo,_bThird,_bOrdThree,_bDelayThree,
    cThird,cOrdThree,cRefThree,_cFourth,_cFifth,bFourth,_lowNine⟩ := ports
  change ActualWidth (u-10)=M at cWidth
  change Admissible M C at cAd
  change carry C M=0 at cFlat
  change (∀ j, nextColumns C M j=B j) at cMap
  change C 0=8 at cHead
  change C 1=4+4*epsilon at cSecond
  change C 2=1+10*epsilon+2*beta+5*zeta at cThird
  change carry C 3=epsilon at cOrdThree
  change carry C (M-3)+zeta=1 at cRefThree
  change
    ((beta=0 ∧ gamma=0 ∧ zeta=1 ∧ xi=0 ∧ eta=0 ∧
        B 3=9 ∧ carry B 4=1 ∧ extended B M (M-4)=9) ∨
     (beta=0 ∧ gamma=1 ∧ B 3=4+9*xi ∧ carry B 4=xi ∧
        extended B M (M-4)+xi=4+eta) ∨
     (beta=1 ∧ gamma=0 ∧ B 3=5+9*xi ∧ carry B 4=xi ∧
        extended B M (M-4)+xi=5+eta) ∨
     (beta=1 ∧ gamma=1 ∧ zeta=0 ∧ xi=1 ∧ eta=1 ∧
        B 3=9 ∧ carry B 4=0 ∧ extended B M (M-4)=0))
    at bFourth
  have cSecondValue : C 1=4 := by omega
  have cThirdValue : C 2=1+2*beta+5*zeta := by omega
  have cOrdinary : carry C 3=0 := by omega
  have cThree := actual_flat_cell C M 3 (B 3) cAd (by omega) cFlat (cMap 3)

  /- The original small-even predecessor argument is used on this
     actual edge. A growing head17 delay cannot emit second4. -/
  obtain ⟨_dClock,dAd,dMap,dWidthRaw⟩ :=
    actual_previous (u-10) (by omega)
  have dIndex : (u-10)-1=u-11 := by omega
  rw [dIndex] at dAd dMap dWidthRaw
  rw [cWidth] at dWidthRaw
  change Admissible (ActualWidth (u-11)) D at dAd
  change (∀ j, nextColumns D (ActualWidth (u-11)) j=C j)
    at dMap
  have dFlat : carry D (ActualWidth (u-11))=0 := by
    apply Classical.byContradiction
    intro nonzero
    have bit : carry D (ActualWidth (u-11))≤1 :=
      carry_bounded D (ActualWidth (u-11)) dAd.2.2.1
        (ActualWidth (u-11)) (Nat.le_refl _)
    have growing : carry D (ActualWidth (u-11))=1 := by omega
    have width : M=ActualWidth (u-11)+1 := by
      simpa only [nextWidth,nonzero,if_false] using dWidthRaw
    have zero := actual_grow_cell D (ActualWidth (u-11)) 0 8
      dAd (by omega) growing ((dMap 0).trans cHead)
    have one := actual_grow_cell D (ActualWidth (u-11)) 1 4
      dAd (by omega) growing ((dMap 1).trans cSecondValue)
    have initial : carry D 0=0 := rfl
    have terminal :
        extended D (ActualWidth (u-11)) (ActualWidth (u-11))=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    have a := zero.aBound
    have next := zero.hiNextBound
    have ordinary := zero.ordinary
    have reflected := zero.reflected
    have delayed := zero.delayed
    have emitted := zero.emitted
    have following := one.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
      at ordinary reflected delayed emitted
    omega
  have dWidth : ActualWidth (u-11)=M := by
    have equal : M=ActualWidth (u-11) := by
      simpa only [nextWidth,dFlat,if_true] using dWidthRaw
    exact equal.symm
  rw [dWidth] at dAd dMap dFlat
  have dZero := actual_flat_cell D M 0 8 dAd (by omega)
    dFlat ((dMap 0).trans cHead)
  have dOne := actual_flat_cell D M 1 4 dAd (by omega)
    dFlat ((dMap 1).trans cSecondValue)
  have dTwo := actual_flat_cell D M 2 (C 2) dAd (by omega)
    dFlat (dMap 2)
  have dThree := actual_flat_cell D M 3 (C 3) dAd (by omega)
    dFlat (dMap 3)
  have dInitial : carry D 0=0 := rfl
  have dHead :
      D 0=4 ∧ carry D 1=0 ∧ carry D (M-1)=0 := by
    have a := dZero.aBound
    have next := dZero.hiNextBound
    have ordinary := dZero.ordinary
    have reflected := dZero.reflected
    have emitted := dZero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,dInitial]
      at ordinary reflected emitted
    omega
  have dSecond :
      D 1=2 ∧ carry D 2=0 ∧ carry D (M-2)=0 := by
    have a := dOne.aBound
    have next := dOne.hiNextBound
    have ordinary := dOne.ordinary
    have reflected := dOne.reflected
    have emitted := dOne.emitted
    omega

  have dThird :
      D 2=beta+3*zeta ∧ carry D 3=0 ∧ carry D (M-3)+zeta=1 := by
    have a := dTwo.aBound
    have next := dTwo.hiNextBound
    have ordinary := dTwo.ordinary
    have reflected := dTwo.reflected
    have emitted := dTwo.emitted
    omega

  /- The original small-even predecessor argument is used on this
     actual edge. A growing head13 delay cannot emit second2. -/
  obtain ⟨_eClock,eAd,eMap,eWidthRaw⟩ :=
    actual_previous (u-11) (by omega)
  have eIndex : (u-11)-1=u-12 := by omega
  rw [eIndex] at eAd eMap eWidthRaw
  rw [dWidth] at eWidthRaw
  change Admissible (ActualWidth (u-12)) E at eAd
  change (∀ j, nextColumns E (ActualWidth (u-12)) j=D j)
    at eMap
  have eFlat : carry E (ActualWidth (u-12))=0 := by
    apply Classical.byContradiction
    intro nonzero
    have bit : carry E (ActualWidth (u-12))≤1 :=
      carry_bounded E (ActualWidth (u-12)) eAd.2.2.1
        (ActualWidth (u-12)) (Nat.le_refl _)
    have growing : carry E (ActualWidth (u-12))=1 := by omega
    have width : M=ActualWidth (u-12)+1 := by
      simpa only [nextWidth,nonzero,if_false] using eWidthRaw
    have zero := actual_grow_cell E (ActualWidth (u-12)) 0 4
      eAd (by omega) growing ((eMap 0).trans dHead.1)
    have one := actual_grow_cell E (ActualWidth (u-12)) 1 2
      eAd (by omega) growing ((eMap 1).trans dSecond.1)
    have initial : carry E 0=0 := rfl
    have terminal :
        extended E (ActualWidth (u-12)) (ActualWidth (u-12))=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    have a := zero.aBound
    have next := zero.hiNextBound
    have ordinary := zero.ordinary
    have reflected := zero.reflected
    have delayed := zero.delayed
    have emitted := zero.emitted
    have following := one.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
      at ordinary reflected delayed emitted
    omega
  have eWidth : ActualWidth (u-12)=M := by
    have equal : M=ActualWidth (u-12) := by
      simpa only [nextWidth,eFlat,if_true] using eWidthRaw
    exact equal.symm
  rw [eWidth] at eAd eMap eFlat
  have eZero := actual_flat_cell E M 0 4 eAd (by omega)
    eFlat ((eMap 0).trans dHead.1)
  have eOne := actual_flat_cell E M 1 2 eAd (by omega)
    eFlat ((eMap 1).trans dSecond.1)
  have eTwo := actual_flat_cell E M 2 (D 2) eAd (by omega)
    eFlat (eMap 2)
  have eThree := actual_flat_cell E M 3 (D 3) eAd (by omega)
    eFlat (eMap 3)
  have eInitial : carry E 0=0 := rfl
  have eHead :
      E 0=2 ∧ carry E 1=0 ∧ carry E (M-1)=0 := by
    have a := eZero.aBound
    have next := eZero.hiNextBound
    have ordinary := eZero.ordinary
    have reflected := eZero.reflected
    have emitted := eZero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,eInitial]
      at ordinary reflected emitted
    omega
  have eSecond :
      E 1=1 ∧ carry E 2=0 ∧ carry E (M-2)=0 := by
    have a := eOne.aBound
    have next := eOne.hiNextBound
    have ordinary := eOne.ordinary
    have reflected := eOne.reflected
    have emitted := eOne.emitted
    omega

  have eThird :
      carry E 3=0 ∧
      ((zeta=0 ∧ E 2=0 ∧ carry E (M-3)=beta) ∨
       (zeta=1 ∧ E 2=1+beta ∧ carry E (M-3)+beta=1)) := by
    have a := eTwo.aBound
    have next := eTwo.hiNextBound
    have ordinary := eTwo.ordinary
    have reflected := eTwo.reflected
    have emitted := eTwo.emitted
    omega
  have eThirdBound : E 2≤2 := by omega

  /- Head2/second1 alone does not select a flat predecessor.
     The actual E2<=2 bound rejects the genuine growing11/9 alias:
     that alias has delayed third digit9. -/
  obtain ⟨_fClock,fAd,fMap,fWidthRaw⟩ :=
    actual_previous (u-12) (by omega)
  have fIndex : (u-12)-1=u-13 := by omega
  rw [fIndex] at fAd fMap fWidthRaw
  rw [eWidth] at fWidthRaw
  change Admissible (ActualWidth (u-13)) F at fAd
  change (∀ j, nextColumns F (ActualWidth (u-13)) j=E j) at fMap
  have fFlat : carry F (ActualWidth (u-13))=0 := by
    apply Classical.byContradiction
    intro nonzero
    have bit : carry F (ActualWidth (u-13))≤1 :=
      carry_bounded F (ActualWidth (u-13)) fAd.2.2.1
        (ActualWidth (u-13)) (Nat.le_refl _)
    have growing : carry F (ActualWidth (u-13))=1 := by omega
    have width : M=ActualWidth (u-13)+1 := by
      simpa only [nextWidth,nonzero,if_false] using fWidthRaw
    have zero := actual_grow_cell F (ActualWidth (u-13)) 0 2
      fAd (by omega) growing ((fMap 0).trans eHead.1)
    have one := actual_grow_cell F (ActualWidth (u-13)) 1 1
      fAd (by omega) growing ((fMap 1).trans eSecond.1)
    have two := actual_grow_cell F (ActualWidth (u-13)) 2 (E 2)
      fAd (by omega) growing (fMap 2)
    have initial : carry F 0=0 := rfl
    have terminal :
        extended F (ActualWidth (u-13)) (ActualWidth (u-13))=1 := by
      simp only [extended,Nat.lt_irrefl,if_false,growing]
    have headPorts :
        F 0=11 ∧ carry F 1=1 ∧
        extended F (ActualWidth (u-13)) (ActualWidth (u-13)-1)=
          1+carry F (ActualWidth (u-13)-1) := by
      have a := zero.aBound
      have next := zero.hiNextBound
      have ordinary := zero.ordinary
      have reflected := zero.reflected
      have delayed := zero.delayed
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,initial]
        at ordinary reflected delayed emitted
      omega
    have secondPorts :
        F 1=9 ∧ carry F 2=1 ∧
        carry F (ActualWidth (u-13)-1)=0 ∧
        carry F (ActualWidth (u-13)-2)=0 ∧
        extended F (ActualWidth (u-13)) (ActualWidth (u-13)-2)=9 := by
      have a := one.aBound
      have inlet := one.hiBound
      have next := one.hiNextBound
      have ordinary := one.ordinary
      have reflected := one.reflected
      have delayed := one.delayed
      have emitted := one.emitted
      omega
    have emitted := two.emitted
    omega
  have fWidth : ActualWidth (u-13)=M := by
    have equal : M=ActualWidth (u-13) := by
      simpa only [nextWidth,fFlat,if_true] using fWidthRaw
    exact equal.symm
  rw [fWidth] at fAd fMap fFlat
  have fZero := actual_flat_cell F M 0 2 fAd (by omega) fFlat
    ((fMap 0).trans eHead.1)
  have fOne := actual_flat_cell F M 1 1 fAd (by omega) fFlat
    ((fMap 1).trans eSecond.1)
  have fTwo := actual_flat_cell F M 2 (E 2) fAd (by omega) fFlat (fMap 2)
  have fThree := actual_flat_cell F M 3 (E 3) fAd (by omega) fFlat (fMap 3)
  have fInitial : carry F 0=0 := rfl
  have fHead :
      F 0=1 ∧ carry F 1=0 ∧ carry F (M-1)=0 := by
    have a := fZero.aBound
    have next := fZero.hiNextBound
    have ordinary := fZero.ordinary
    have reflected := fZero.reflected
    have emitted := fZero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,fInitial]
      at ordinary reflected emitted
    omega
  have fSecond :
      F 1=0 ∧ carry F 2=0 ∧ carry F (M-2)=1 := by
    have a := fOne.aBound
    have next := fOne.hiNextBound
    have ordinary := fOne.ordinary
    have reflected := fOne.reflected
    have emitted := fOne.emitted
    omega
  have fThird :
      carry F 3=1 ∧
      ((zeta=0 ∧ F 2=10 ∧ carry F (M-3)=0) ∨
       (zeta=1 ∧ F 2=10+beta ∧ carry F (M-3)+beta=1)) := by
    have a := fTwo.aBound
    have next := fTwo.hiNextBound
    have ordinary := fTwo.ordinary
    have reflected := fTwo.reflected
    have emitted := fTwo.emitted
    omega

  /- The SAME actual F head1 cannot be a flat image.
     G at u-14 is therefore growing, with true width J+1=M.
     Its third delayed digit controls this SAME F3. -/
  obtain ⟨_gClock,gAd,gMap,gWidthRaw⟩ :=
    actual_previous (u-13) (by omega)
  have gIndex : (u-13)-1=u-14 := by omega
  rw [gIndex] at gAd gMap gWidthRaw
  rw [fWidth] at gWidthRaw
  change Admissible J G at gAd
  change (∀ j, nextColumns G J j=F j) at gMap
  have gInitial : carry G 0=0 := rfl
  have gGrowing : carry G J=1 := by
    have bit : carry G J≤1 := carry_bounded G J gAd.2.2.1 J (Nat.le_refl J)
    by_cases flat : carry G J=0
    · have width : M=J := by
        simpa only [nextWidth,flat,if_true] using gWidthRaw
      have zero := actual_flat_cell G J 0 1 gAd (by omega) flat
        ((gMap 0).trans fHead.1)
      have positive := gAd.2.1
      have a := zero.aBound
      have next := zero.hiNextBound
      have reflected := zero.reflected
      have emitted := zero.emitted
      simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,gInitial]
        at reflected emitted
      omega
    · omega
  have gWidth : J+1=M := by
    have equal : M=J+1 := by
      simpa only [nextWidth,gGrowing,Nat.one_ne_zero,if_false] using gWidthRaw
    exact equal.symm
  have gRoom : 5≤J := by omega
  have gZero := actual_grow_cell G J 0 1 gAd (by omega) gGrowing
    ((gMap 0).trans fHead.1)
  have gOne := actual_grow_cell G J 1 0 gAd (by omega) gGrowing
    ((gMap 1).trans fSecond.1)
  have gTwo := actual_grow_cell G J 2 (F 2) gAd (by omega) gGrowing (gMap 2)
  have gThree := actual_grow_cell G J 3 (F 3) gAd (by omega) gGrowing (gMap 3)
  have gTerminal : extended G J J=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,gGrowing]
  have gHead :
      G 0=10 ∧ carry G 1=1 ∧
      extended G J (J-1)=carry G (J-1) := by
    have positive := gAd.2.1
    have a := gZero.aBound
    have next := gZero.hiNextBound
    have ordinary := gZero.ordinary
    have reflected := gZero.reflected
    have delayed := gZero.delayed
    have emitted := gZero.emitted
    simp only [Nat.sub_zero,Nat.zero_add,Nat.add_zero,gInitial]
      at ordinary reflected delayed emitted
    omega
  have gSecond :
      G 1=9 ∧ carry G 2=1 ∧ carry G (J-1)=0 ∧ carry G (J-2)=0 ∧
      extended G J (J-2)=9 := by
    have a := gOne.aBound
    have inlet := gOne.hiBound
    have next := gOne.hiNextBound
    have ordinary := gOne.ordinary
    have reflected := gOne.reflected
    have delayed := gOne.delayed
    have emitted := gOne.emitted
    omega
  have gThird :
      carry G 3=0 ∧
      ((zeta=0 ∧ G 2=0) ∨ (zeta=1 ∧ G 2=beta)) ∧
      extended G J (J-3)=G 2+carry G (J-3) := by
    have a := gTwo.aBound
    have next := gTwo.hiNextBound
    have ordinary := gTwo.ordinary
    have reflected := gTwo.reflected
    have delayed := gTwo.delayed
    have emitted := gTwo.emitted
    omega
  have fFourthBounds : G 2≤F 3 ∧ F 3≤G 2+10 := by
    have ordinary := gThird.1
    have emitted := gThree.emitted
    rw [ordinary,Nat.add_zero] at emitted
    have residue : G 3%10<10 := Nat.mod_lt _ (by decide)
    have inlet := gThree.hiBound
    omega

  /- Test zeta=1 against the SAME four actual fourth cells.
     The beta0 branch requires F3>=14 but G gives F3<=10.
     The beta1 branch requires F3=0 but G gives F3>=1. -/
  have zetaZero : zeta=0 := by
    apply Classical.byContradiction
    intro nonzero
    have zetaOne : zeta=1 := by omega
    have cCases :
        (beta=0 ∧ gamma=0 ∧ C 3=4 ∧ carry C (M-4)=1) ∨
        (beta=0 ∧ gamma=1 ∧ C 3=2+4*xi ∧ carry C (M-4)=xi) ∨
        (beta=1 ∧ gamma=0 ∧ C 3=2+5*xi ∧ carry C (M-4)+xi=1) := by
      have a := cThree.aBound
      have next := cThree.hiNextBound
      have reflected := cThree.reflected
      have emitted := cThree.emitted
      omega
    have dCases :
        (beta=0 ∧ gamma=0 ∧ D 3=2 ∧ carry D (M-4)=0) ∨
        (beta=0 ∧ gamma=1 ∧ D 3=1+2*xi ∧ carry D (M-4)=0) ∨
        (beta=1 ∧ gamma=0 ∧ D 3=1+2*xi ∧ carry D (M-4)=xi) := by
      have a := dThree.aBound
      have next := dThree.hiNextBound
      have reflected := dThree.reflected
      have emitted := dThree.emitted
      omega
    have eCases :
        (beta=0 ∧ gamma=0 ∧ E 3=11) ∨
        (beta=0 ∧ gamma=1 ∧ E 3=10+xi) ∨
        (beta=1 ∧ gamma=0 ∧ E 3=xi) := by
      have a := eThree.aBound
      have next := eThree.hiNextBound
      have reflected := eThree.reflected
      have emitted := eThree.emitted
      omega
    by_cases betaZero : beta=0
    · have fLower : 14≤F 3 := by
        have a := fThree.aBound
        have next := fThree.hiNextBound
        have reflected := fThree.reflected
        have emitted := fThree.emitted
        omega
      have gThirdZero : G 2=0 := by omega
      omega
    · have betaOne : beta=1 := by omega
      have fFourthZero : F 3=0 := by
        have a := fThree.aBound
        have next := fThree.hiNextBound
        have reflected := fThree.reflected
        have emitted := fThree.emitted
        omega
      have gThirdOne : G 2=1 := by omega
      omega

  have dThirdValue : D 2=beta := by omega
  have dRefThree : carry D (M-3)=1 := by omega
  have eThirdValue : E 2=0 := by omega
  have eRefThree : carry E (M-3)=beta := by omega
  have fThirdValue : F 2=10 := by omega
  have fRefThree : carry F (M-3)=0 := by omega
  have gThirdValue : G 2=0 := by omega
  have gDelayThree : extended G J (J-3)=carry G (J-3) := by omega
  have fFourth :
      F 3=G 3%10+carry G (J-3) ∧ F 3≤10 := by
    have emitted := gThree.emitted
    rw [gThird.1,Nat.add_zero] at emitted
    omega
  have dFourth :
      C 3=D 3%10+(D 3+carry D (M-4))%10 ∧
      carry D 4=D 3/10 ∧
      carry D (M-3)=(D 3+carry D (M-4))/10 := by
    have emitted := dThree.emitted
    have ordinary := dThree.ordinary
    rw [dThird.2.1,Nat.add_zero] at emitted ordinary
    exact ⟨emitted,ordinary,dThree.reflected⟩
  have eFourth :
      D 3=E 3%10+(E 3+carry E (M-4))%10 ∧
      carry E 4=E 3/10 ∧
      carry E (M-3)=(E 3+carry E (M-4))/10 := by
    have emitted := eThree.emitted
    have ordinary := eThree.ordinary
    rw [eThird.1,Nat.add_zero] at emitted ordinary
    exact ⟨emitted,ordinary,eThree.reflected⟩
  have fFourthPorts :
      E 3=(F 3+1)%10+(F 3+carry F (M-4))%10 ∧
      carry F 4=(F 3+1)/10 ∧
      carry F (M-3)=(F 3+carry F (M-4))/10 := by
    have emitted := fThree.emitted
    have ordinary := fThree.ordinary
    rw [fThird.1] at emitted ordinary
    exact ⟨emitted,ordinary,fThree.reflected⟩

  /- The remaining beta0 profile retains F3=9 with its own
     ordinary carry1; it is not replaced by the F3=4 alias. -/
  have betaZeroProfile :
      beta=0 → gamma=1 ∧ C 3=12+4*xi ∧ D 3=16+2*xi ∧
      E 3=8+xi ∧
      ((xi=0 ∧ F 3=3 ∧ carry F 4=0 ∧ carry F (M-4)=1) ∨
       (xi=1 ∧ (F 3=4 ∨ F 3=9) ∧ carry F (M-4)=0)) := by
    intro betaZero
    have gammaOne : gamma=1 := by omega
    have bValue : B 3=4+9*xi := by omega
    have cValue : C 3=12+4*xi := by
      have a := cThree.aBound
      have next := cThree.hiNextBound
      have reflected := cThree.reflected
      have emitted := cThree.emitted
      omega
    have dValue : D 3=16+2*xi := by
      have a := dThree.aBound
      have next := dThree.hiNextBound
      have reflected := dThree.reflected
      have emitted := dThree.emitted
      omega
    have eValue : E 3=8+xi := by
      have a := eThree.aBound
      have next := eThree.hiNextBound
      have reflected := eThree.reflected
      have emitted := eThree.emitted
      omega
    have fCases :
        (xi=0 ∧ F 3=3 ∧ carry F 4=0 ∧ carry F (M-4)=1) ∨
        (xi=1 ∧ (F 3=4 ∨ F 3=9) ∧ carry F (M-4)=0) := by
      have a := fThree.aBound
      have next := fThree.hiNextBound
      have ordinary := fThree.ordinary
      have reflected := fThree.reflected
      have emitted := fThree.emitted
      omega
    exact ⟨gammaOne,cValue,dValue,eValue,fCases⟩

  have gammaZeroProfile :
      gamma=0 → beta=1 ∧ xi=0 ∧ C 3=12 ∧ D 3=16 ∧
      E 3=18 ∧ F 3=8 ∧ carry F 4=0 ∧ carry F (M-4)=1 := by
    intro gammaZero
    have betaOne : beta=1 := by omega
    have bValue : B 3=5+9*xi := by omega
    have cValue : C 3=12+5*xi := by
      have a := cThree.aBound
      have next := cThree.hiNextBound
      have reflected := cThree.reflected
      have emitted := cThree.emitted
      omega
    have dValue : D 3=16+2*xi := by
      have a := dThree.aBound
      have next := dThree.hiNextBound
      have reflected := dThree.reflected
      have emitted := dThree.emitted
      omega
    have eForce : xi=0 ∧ E 3=18 := by
      have a := eThree.aBound
      have next := eThree.hiNextBound
      have reflected := eThree.reflected
      have emitted := eThree.emitted
      omega
    have fForce : F 3=8 ∧ carry F 4=0 ∧ carry F (M-4)=1 := by
      have a := fThree.aBound
      have next := fThree.hiNextBound
      have ordinary := fThree.ordinary
      have reflected := fThree.reflected
      have emitted := fThree.emitted
      omega
    exact ⟨betaOne,eForce.1,by omega,by omega,eForce.2,
      fForce.1,fForce.2.1,fForce.2.2⟩

  exact ⟨original,oldPorts,room,zetaZero,
    dWidth,dAd,dFlat,dMap,dHead.1,dSecond.1,dHead.2.1,dSecond.2.1,
    dHead.2.2,dSecond.2.2,dThirdValue,dThird.2.1,dRefThree,
    eWidth,eAd,eFlat,eMap,eHead.1,eSecond.1,eHead.2.1,eSecond.2.1,
    eHead.2.2,eSecond.2.2,eThirdValue,eThird.1,eRefThree,
    fWidth,fAd,fFlat,fMap,fHead.1,fSecond.1,fHead.2.1,fSecond.2.1,
    fHead.2.2,fSecond.2.2,fThirdValue,fThird.1,fRefThree,
    gRoom,gWidth,gAd,gGrowing,gMap,gHead.1,gSecond.1,gHead.2.1,
    gSecond.2.1,gSecond.2.2.1,gSecond.2.2.2.1,gThirdValue,gThird.1,
    gDelayThree,fFourth.1,fFourth.2,dFourth,eFourth,fFourthPorts,
    betaZeroProfile,gammaZeroProfile⟩

theorem same_growing_fourteen_eight_zero
    (u : Nat) (time : 14≤u) (held : FourteenEightAncestorAt u) :
    FourteenEightZeroAt u := by
  refine ⟨held,?_⟩
  intro secondOne supplied epsilonZero
  exact (same_growing_fifteen_eight_zero u time held secondOne supplied
    epsilonZero).2.2

open Direct196Nongrowth.TwoEntry1191ZeroNinePredecessor
open Direct196Nongrowth.TwoEntry1191ZeroTenOrigins
open Direct196Nongrowth.TwoEntry1191ZeroTenFourth
open Direct196Nongrowth.TwoEntry1191ZeroTenReturn
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196History100
open Direct196Nongrowth.TwoEntry1191Deviation
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.TwoEntry1191ZeroFlatReturn
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntry1191ZeroFlatOneExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFlatSeven
open Direct196Nongrowth.TwoEntry1191ZeroTenLate

def SuppliedEightZeroAt (t : Nat) : Prop :=
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenEightZeroAt (b-3))

theorem same_supplied_eight_zero
    (t : Nat) (time : 110≤t) (previous : SuppliedEightAncestorAt t) :
    SuppliedEightZeroAt t := by
  intro r count s b clock zero origin earlier held
  have joined := previous r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 14≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_fourteen_eight_zero (b-3) earlierRoom
    (joined.2.2 growing)

theorem same_supplied_k2_1191_zero_eight_zero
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
    (((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t) ∧ SuppliedEightZeroAt t := by
  have whole := same_supplied_k2_1191_zero_eight_ancestor
    t L d time canonical minimal palindrome W e g flat low incoming
    growing later profile prefix1191
  exact ⟨whole,same_supplied_eight_zero t time whole.2⟩

end Direct196Nongrowth.TwoEntry1191ZeroEightZero
