import P196.Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious

/- SOURCE_ONLY_UNCOMPILED.
This implication consumes the complete corrected f427 five-step record,
retained by the exact 4d7 FiveStepPreviousAt supplier. The actual rows are
U at b-3=s-4 and D at b-2=s-3; coefficient indices3 and4 are unchanged.
The fifteen-input C14 record alone does not supply this full future history.
Both reflected aliases for U4=9 remain. No original caller is strengthened.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepZeroFourth
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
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

def FiveStepZeroFourthAt (b : Nat) : Prop :=
  let U := ActualColumns (b-3)
  let D := ActualColumns (b-2)
  let N := ActualWidth (b-3)
  let K := ActualWidth (b-2)
  (U 4=9 ∧
    ((carry U (N-4)=0 ∧ D 4=9 ∧ carry D (K-5)=1) ∨
     (carry U (N-4)=1 ∧ D 4=10))) ∨
  (U 4=18 ∧ carry U (N-4)=1 ∧ D 4=9 ∧ carry D (K-5)=1)

theorem same_five_step_zero_fourth_boundary
    (b s : Nat) (held : FlatFourNineFiveStepAt b s) :
    FlatFourNineFiveStepAt b s ∧
      b-3=s-4 ∧ b-2=s-3 ∧ b-1=s-2 ∧
      (ActualColumns (b-3) 3=0 →
        (ActualColumns (b-3) 4=9 ∨ ActualColumns (b-3) 4=18) ∧
        FiveStepZeroFourthAt b) := by
  have supplied := held
  dsimp only [FlatFourNineFiveStepAt] at supplied
  obtain ⟨_origin,_flat,bRoom,sTime,_bTime,_cTime,_dTime,uRoom,
    _bAd,_cAd,dAd,uAd,_cFlat,dFlat,uGrow,
    _bWidth,_cWidth,dWidth,_cMap,dMap,uMap,
    _cHead,_cSecond,_cOrdOne,_cOrdTwo,_cOrdThree,_cOrdFour,
    _cRefOne,_cRefTwo,_cRefThree,_cThirds,_cFourths,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dOrdThree,_dOrdFour,
    _dRefOne,_dRefTwo,_dRefThree,_dThirds,dFourths,
    _uHead,_uOrdOne,_uSeconds,_uOrdThree,uOrdAlias,
    _uRefTwo,_uRefThree,_uRefFour,uModes,_lastHead,_excluded⟩ := supplied
  refine ⟨held,by omega,by omega,by omega,?_⟩
  intro uZero
  let U := ActualColumns (b-3)
  let D := ActualColumns (b-2)
  let N := ActualWidth (b-3)
  let K := ActualWidth (b-2)
  change U 3=0 at uZero
  change 5≤N at uRoom
  change K=N+1 at dWidth
  change Admissible N U at uAd
  change Admissible K D at dAd
  change carry U N=1 at uGrow
  change carry D K=0 at dFlat
  change (∀ j, nextColumns U N j=D j) at uMap
  change (∀ j, nextColumns D K j=ActualColumns (b-1) j) at dMap
  have terminalPair : ActualColumns s 2=12 ∧ ActualColumns s 3=12 := by
    rcases uModes with first | second | last
    · omega
    · omega
    · exact ⟨last.1,last.2.1⟩
  have dPorts : D 3=8 ∧ carry D (K-4)=1 := by
    rcases dFourths with first | second | third | fourth <;> omega
  have uOrdFour : carry U 4=0 := by
    rcases uOrdAlias with zero | nine <;> omega
  have uDelay := folded_delay_update U N 3 (by omega) uAd.2.2.2.1
  rw [show N-1-3=N-4 by omega] at uDelay
  have uCut := carry_bounded U N uAd.2.2.1 (N-4) (by omega)
  have uDelayExact : extended U N (N-4)=carry U (N-4) := by omega
  have uCell := actual_grow_cell U N 4 (D 4) uAd
    (by omega) uGrow (uMap 4)
  have dCell := actual_flat_cell D K 4 (ActualColumns (b-1) 4) dAd
    (by omega) dFlat (dMap 4)
  rcases uCell with ⟨uBound,uLow,uHigh,uLowNext,uHighNext,
    uOrd,uRef,uNextDelay,uEmit⟩
  rcases dCell with ⟨dBound,dLow,dHigh,dLowNext,dHighNext,dOrd,dRef,dEmit⟩
  have emitted : D 4=U 4%10+carry U (N-4) := by omega
  have dLower : 9≤D 4 := by omega
  have alternatives : U 4=9 ∨ U 4=18 := by omega
  have exactAliases : FiveStepZeroFourthAt b := by
    dsimp only [FiveStepZeroFourthAt]
    change (U 4=9 ∧
      ((carry U (N-4)=0 ∧ D 4=9 ∧ carry D (K-5)=1) ∨
       (carry U (N-4)=1 ∧ D 4=10))) ∨
      (U 4=18 ∧ carry U (N-4)=1 ∧ D 4=9 ∧ carry D (K-5)=1)
    rcases alternatives with nine | eighteen
    · left
      refine ⟨nine,?_⟩
      by_cases low : carry U (N-4)=0
      · exact Or.inl ⟨low,by omega,by omega⟩
      · exact Or.inr ⟨by omega,by omega⟩
    · exact Or.inr ⟨eighteen,by omega,by omega,by omega⟩
  exact ⟨alternatives,exactAliases⟩

theorem same_five_step_previous_zero_fourth
    (b s : Nat) (held : FiveStepPreviousAt b s) :
    FiveStepPreviousAt b s ∧
      b-3=s-4 ∧ b-2=s-3 ∧ b-1=s-2 ∧
      (ActualColumns (b-3) 3=0 →
        (ActualColumns (b-3) 4=9 ∨ ActualColumns (b-3) 4=18) ∧
        FiveStepZeroFourthAt b) := by
  have supplied : FlatFourNineFiveStepAt b s := held.1
  have boundary := same_five_step_zero_fourth_boundary b s supplied
  exact ⟨held,boundary.2⟩

end Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepZeroFourth
