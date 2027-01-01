import P196.Direct196Overflow.AZeroUniformFirstHigh

/-!
The SAME first-G14 witness has a complete post-high center interface.
The odd preceding nine run supplies actual NineTail/H5 at that first
high cell. If the existing HighSuccessor then terminates at its even
G/F center, the genuine H center is eighteen with correlated adjacent
five/fourteen coefficients. Both actual H carry choices are retained.
The supplied LowNine/H5 state lies beyond the center, so its existing
exit theorem's strict room premise is false. No center exclusion or
global A claim is made.
The two private physical helpers are literal 70e140 donors.
All source remains uncompiled.
-/
namespace Direct196Overflow.AZeroFirstHighCenterBoundary
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetExitConsumers
open Direct196Overflow.AZeroZeroResetHighCenter
open Direct196Overflow.AZeroLowNineTransfer
open Direct196Overflow.AZeroHighSevenTransfer
open Direct196Overflow.AZeroHighZeroControl
open Direct196Overflow.AZeroTwelveHighTransfer
open Direct196Overflow.AZeroOneLowTransfer
open Direct196Overflow.AZeroInitialZeroFirstHit
open Direct196Overflow.AZeroUniformFirstHigh
set_option autoImplicit false
set_option Elab.async false

private theorem growing_delay (s u : State) (a : Nat)
    (ht : Transition s a u) (hg : s.overflow = 1) :
    u.delay.toNat = (a+u.high)%10 := by
  have hd := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  simpa [nextState,hg] using hd

private theorem physical_steps (N i : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (hi : i<N-1) :
    Transition (actualState (N-1) h i) (h i) (actualState (N-1) h (i+1)) ∧
    Transition (actualState N g i) (g i) (actualState N g (i+1)) ∧
    Transition (actualState N f i) (f i) (actualState N f (i+1)) ∧
    Transition (actualState (N+1) e i) (e i) (actualState (N+1) e (i+1)) ∧
    emit (actualState (N-1) h i) (h i) (actualState (N-1) h (i+1)).high=g i ∧
    emit (actualState N g i) (g i) (actualState N g (i+1)).high=f i ∧
    emit (actualState N f i) (f i) (actualState N f (i+1)).high=e i ∧
    emit (actualState (N+1) e i) (e i) (actualState (N+1) e (i+1)).high=d i := by
  exact ⟨actual_transition_full _ _ rows.hAd i hi,
    actual_transition_full _ _ rows.gAd i (by omega),
    actual_transition_full _ _ rows.fAd i (by omega),
    actual_transition_full _ _ rows.eAd i (by omega),
    (actual_emit_full _ _ rows.hAd i hi).trans (rows.hMap i (by omega)),
    (actual_emit_full _ _ rows.gAd i (by omega)).trans (rows.gMap i (by omega)),
    (actual_emit_full _ _ rows.fAd i (by omega)).trans (rows.fMap i (by omega)),
    (actual_emit_full _ _ rows.eAd i (by omega)).trans (rows.eMap i (by omega))⟩

/-- Recover the actual entry ports from the final supplied nine-run
column. The run parity determines H5; no H4/H5 cast is made. -/
private theorem first_high_entry
    (N b k : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (lower : b≤k) (room : 2*k<N) (odd : (k-b)%2=1)
    (run : ∀ i, b≤i → i<k →
      g i=9 ∧ NineTail (actualState N g i) (actualState N f i)
        (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) (nineBalance (i-b))) :
    0<k ∧
    NineTail (actualState N g k) (actualState N f k)
      (actualState (N+1) e k) ∧
    Balance (actualState (N-1) h k) 5 := by
  have strict : b<k := by
    by_cases same : b=k
    · subst b
      simp at odd
    · omega
  have positive : 0<k := by omega
  have previous : k-1+1=k := by omega
  have previousRoom : k-1<N-1 := by omega
  have atPrevious := run (k-1) (by omega) (by omega)
  have even : (k-1-b)%2=0 := by omega
  have beforeBalance : Balance (actualState (N-1) h (k-1)) 4 := by
    simpa only [nineBalance,even,if_pos rfl] using atPrevious.2.2
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
    physical_steps N (k-1) h g f e d rows previousRoom
  have alternatives := nine_tail_step _ _ _ _ _ _ _ _ _ _
    atPrevious.2.1 gt ft et gm fm em (rows.binary (k-1) (by omega))
  have nextTail : NineTail (actualState N g ((k-1)+1))
      (actualState N f ((k-1)+1)) (actualState (N+1) e ((k-1)+1)) := by
    rcases alternatives with stay | fourteen | seventeen
    · exact stay.2.2.2.2
    · have nine := atPrevious.1
      omega
    · have nine := atPrevious.1
      omega
  have nextBalance := balance_step _ _ (h (k-1)) 4 9 ht beforeBalance
    (hm.trans atPrevious.1) (by decide) (by decide)
  refine ⟨positive,?_,?_⟩
  · simpa only [previous] using nextTail
  · simpa only [previous,Nat.reduceSub] using nextBalance

/-- Exact surviving even-center interface, with all four original
Terminal contracts and both actual H ordinary-carry alternatives.
The later LowNine state is retained together with its failed room guard. -/
def FirstHighEvenCenterAt (N k : Nat) (h g f e d : Nat → Nat) : Prop :=
  N=2*(k+1) ∧ FourCenters N h g f e ∧
  inputCenter (N-1) h=some 18 ∧ inputCenter N g=none ∧
  inputCenter N f=none ∧ inputCenter (N+1) e=some 0 ∧
  inputCenter (N+1) d=some 0 ∧
  h k=18 ∧ carry h k≤1 ∧ carry h (k+1)=1 ∧
  h (k-1)=5+9*carry h k ∧ h (k+1)=5+9*carry h k ∧
  carry h ((N-1)-k)=1 ∧
  carry h ((N-1)-(k-1))=carry h k ∧
  Ports (actualState (N-1) h (k+1)) 1 1 (carry h k) ∧
  (actualState (N-1) h k).delay.toNat+carry h k=6 ∧
  (actualState (N-1) h (k+1)).delay.toNat=8+carry h k ∧
  g (k+1)=14 ∧ f (k+1)=9 ∧ e (k+1)=0 ∧ d (k+1)=0 ∧
  LowNine (actualState N g (k+2)) (actualState N f (k+2))
    (actualState (N+1) e (k+2)) ∧
  Balance (actualState (N-1) h (k+2)) 5 ∧
  ¬ 2*(k+2)≤N-1

private theorem actual_first_high_even_center
    (N k : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (positive : 0<k)
    (value : g k=14)
    (balance : Balance (actualState (N-1) h k) 5)
    (control : HighSuccessor N (k+1) h g f e d)
    (center : N=2*(k+1)) :
    FirstHighEvenCenterAt N k h g f e d := by
  have domain : k<N-1 := by omega
  have previousDomain : k-1<N-1 := by omega
  have nextDomain : k+1<N-1 := by omega
  have previous : k-1+1=k := by omega
  have highIndex : (N-1)-k=k+1 := by omega
  have nextHighIndex : (N-1)-(k+1)=k := by omega
  have beforeHighIndex : (N-1)-(k-1)=k+2 := by omega
  have cap := rows.hAd.2.2.1 k domain
  have parity := rows.hAd.2.2.2.2 k domain (by omega)
  have low : carry h k≤1 := balance.2.1
  have nextLowBound := carry_bounded h (N-1) rows.hAd.2.2.1 (k+1) (by omega)
  have quotient : carry h (k+1)=(h k+carry h k)/10 := rfl
  have balanceEq :
      (actualState (N-1) h k).delay.toNat+carry h k=5+carry h (k+1) := by
    simpa only [actualState,highIndex] using balance.2.2.2
  have ht := actual_transition_full (N-1) h rows.hAd k domain
  have hm := (actual_emit_full (N-1) h rows.hAd k domain).trans
    (rows.hMap k (by omega))
  have emitted :
      (h k+(actualState (N-1) h k).low)%10+
        (actualState (N-1) h k).delay.toNat=14 := by
    simpa only [emit,balance.1,Nat.one_ne_zero,if_false] using hm.trans value
  change (h k+carry h k)%10+(actualState (N-1) h k).delay.toNat=14 at emitted
  have eighteen : h k=18 := by omega
  have nextLow : carry h (k+1)=1 := by omega
  have delay : (actualState (N-1) h k).delay.toNat+carry h k=6 := by omega
  have previousTransition :=
    actual_transition_full (N-1) h rows.hAd (k-1) previousDomain
  have previousDelay := growing_delay _ _ (h (k-1)) previousTransition rows.hEnd
  rw [previous] at previousDelay
  change (actualState (N-1) h k).delay.toNat=
    (h (k-1)+carry h ((N-1)-k))%10 at previousDelay
  rw [highIndex,nextLow] at previousDelay
  have previousCap := rows.hAd.2.2.1 (k-1) previousDomain
  have previousLow := carry_bounded h (N-1) rows.hAd.2.2.1 (k-1) (by omega)
  have previousQuotient :
      carry h ((k-1)+1)=(h (k-1)+carry h (k-1))/10 := rfl
  rw [previous] at previousQuotient
  have priorValue : h (k-1)=5+9*carry h k := by omega
  have reflected := rows.hAd.2.2.2.1 (k+1) nextDomain
  have reflectedIndex : (N-1)-1-(k+1)=k-1 := by omega
  rw [reflectedIndex] at reflected
  have followingValue : h (k+1)=5+9*carry h k := by omega
  have followingQuotient :
      carry h ((k+1)+1)=(h (k+1)+carry h (k+1))/10 := rfl
  have join : k+1+1=k+2 := by omega
  rw [join] at followingQuotient
  have beforeHigh : carry h ((N-1)-(k-1))=carry h k := by
    rw [beforeHighIndex]
    omega
  have currentHigh : carry h ((N-1)-k)=1 := by
    rw [highIndex]
    exact nextLow
  have nextPorts : Ports (actualState (N-1) h (k+1)) 1 1 (carry h k) := by
    refine ⟨rows.hEnd,nextLow,?_⟩
    change carry h ((N-1)-(k+1))=carry h k
    rw [nextHighIndex]
  have nextDelay := growing_delay _ _ (h k) ht rows.hEnd
  change (actualState (N-1) h (k+1)).delay.toNat=
    (h k+carry h ((N-1)-(k+1)))%10 at nextDelay
  rw [eighteen,nextHighIndex] at nextDelay
  have nextDelayExact :
      (actualState (N-1) h (k+1)).delay.toNat=8+carry h k := by omega
  have actual :
      g (k+1)=14 ∧ f (k+1)=9 ∧ e (k+1)=0 ∧ d (k+1)=0 ∧
      LowNine (actualState N g (k+2)) (actualState N f (k+2))
        (actualState (N+1) e (k+2)) ∧
      Balance (actualState (N-1) h (k+2)) 5 := by
    rcases control.2 with fourteen | sixteen
    · obtain ⟨g14,f9,e0,d0,tail,nextBalance,_stop⟩ := fourteen
      refine ⟨g14,f9,e0,d0,?_,?_⟩
      · simpa only [join] using tail
      · simpa only [join] using nextBalance
    · obtain ⟨_g16,_f14,_e5,_d11,_tail,_b7,room⟩ := sixteen
      omega
  have hOdd : (N-1)%2=1 := by omega
  have nEven : N%2=0 := by omega
  have eOdd : (N+1)%2=1 := by omega
  have hHalf : (N-1)/2=k := by omega
  have eHalf : (N+1)/2=k+1 := by omega
  have hCenter : inputCenter (N-1) h=some 18 := by
    simp only [inputCenter,hOdd,Nat.one_ne_zero,if_false,hHalf,eighteen]
  have gCenter : inputCenter N g=none := by
    simp only [inputCenter,nEven,if_pos rfl]
  have fCenter : inputCenter N f=none := by
    simp only [inputCenter,nEven,if_pos rfl]
  have eCenter : inputCenter (N+1) e=some 0 := by
    simp only [inputCenter,eOdd,Nat.one_ne_zero,if_false,eHalf,actual.2.2.1]
  have dCenter : inputCenter (N+1) d=some 0 := by
    simp only [inputCenter,eOdd,Nat.one_ne_zero,if_false,eHalf,actual.2.2.2.1]
  exact ⟨center,control.1,hCenter,gCenter,fCenter,eCenter,dCenter,
    eighteen,low,nextLow,priorValue,followingValue,currentHigh,beforeHigh,
    nextPorts,delay,nextDelayExact,actual.1,actual.2.1,actual.2.2.1,
    actual.2.2.2.1,actual.2.2.2.2.1,actual.2.2.2.2.2,by omega⟩

/-- Full physical rows and whole first-high record stay first. Only the
genuine even-center implication is added; every unhandled post-high
alternative remains in the complete original HighSuccessor. -/
def FirstHighPostAt (N start : Nat) (h g f e d : Nat → Nat) : Prop :=
  PhysicalSuffix N h g f e d ∧ FirstHighAt N start h g f e d ∧
  ∃ b k, start≤b ∧ b≤k ∧ 2*k<N ∧ (k-b)%2=1 ∧
    (∀ i, i<k → g i≤9) ∧
    (∀ i, b≤i → i<k →
      g i=9 ∧ NineTail (actualState N g i) (actualState N f i)
        (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) (nineBalance (i-b))) ∧
    g k=14 ∧ f k=9 ∧ e k=0 ∧ d k=0 ∧
    HighTail (actualState N g (k+1)) (actualState N f (k+1))
      (actualState (N+1) e (k+1)) ∧
    Balance (actualState (N-1) h (k+1)) 9 ∧
    HighSuccessor N (k+1) h g f e d ∧
    NineTail (actualState N g k) (actualState N f k)
      (actualState (N+1) e k) ∧
    Balance (actualState (N-1) h k) 5 ∧
    (N=2*(k+1) → FirstHighEvenCenterAt N k h g f e d)

theorem actual_supplied_first_high_post
    (N start : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (given : FirstHighAt N start h g f e d) :
    FirstHighPostAt N start h g f e d := by
  refine ⟨rows,given,?_⟩
  obtain ⟨b,k,lower,bk,room,odd,prefix,run,g14,f9,e0,d0,high,balance,control⟩ := given
  obtain ⟨positive,currentTail,currentBalance⟩ :=
    first_high_entry N b k h g f e d rows bk room odd run
  refine ⟨b,k,lower,bk,room,odd,prefix,run,g14,f9,e0,d0,high,balance,
    control,currentTail,currentBalance,?_⟩
  intro center
  exact actual_first_high_even_center N k h g f e d rows positive
    g14 currentBalance control center


/-- Original first-high data first, with the SAME selected rows and
complete supplied post-high interface. No center or carry guard is added
to the original caller. -/
def FirstHighPostResetData (t L m : Nat) (d e f : Nat → Nat) : Prop :=
  FirstHighResetData t L m d e f ∧
  ∃ g h : Nat → Nat,
    SelectedResetHistory t (L-1) m f g h ∧
    SuffixOutcome (L-1) (m+5)
      (columnSum h ((L-1)-1)) (columnSum g (L-1))
      (columnSum f (L-1)) (columnSum e L) (columnSum d L) ∧
    FirstHighPostAt (L-1) (m+6)
      (columnSum h ((L-1)-1)) (columnSum g (L-1))
      (columnSum f (L-1)) (columnSum e L) (columnSum d L)

theorem actual_supplied_first_high_post_data
    (t L m : Nat) (d e f : Nat → Nat)
    (given : FirstHighResetData t L m d e f) :
    FirstHighPostResetData t L m d e f := by
  refine ⟨given,?_⟩
  obtain ⟨_old,g,h,history,outcome,firstHigh⟩ := given
  exact ⟨g,h,history,outcome,
    actual_supplied_first_high_post (L-1) (m+6)
      (columnSum h ((L-1)-1)) (columnSum g (L-1))
      (columnSum f (L-1)) (columnSum e L) (columnSum d L)
      outcome.1 firstHigh⟩

/-- Whole original-seven-input endpoint retained. The new conclusion
describes the actual terminal interface; it does not remove that arm. -/
theorem actual_first_hit_post_high
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L = 1)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t+1))) :
    (((((((((((AZeroFollowerElevenExclusion.ZeroFollowerFrontier t L d ∧
      (∀ (m : Nat) (e f : Nat → Nat), L = 2*m+13 →
        Canonical (orbit 196 (t-1)) e L →
        Canonical (orbit 196 (t-2)) f (L-1) →
        carry (columnSum e L) L = 0 →
        carry (columnSum f (L-1)) (L-1) = 1 →
        wordPrefix (columnSum e L) (m+5) = ZeroGapA.source m 10 →
        wordPrefix (columnSum f (L-1)) (m+5) =
          ZeroGapASecond.join [14,14,0] m 0 [14,14] →
        AZeroThirteenSameHistory.ThirteenBoundaryData t m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat), 2*m+13≤L →
      Canonical (orbit 196 (t-1)) e L →
      Canonical (orbit 196 (t-2)) f (L-1) →
      carry (columnSum e L) L=0 →
      carry (columnSum f (L-1)) (L-1)=1 →
      wordPrefix (columnSum e L) (m+5)=ZeroGapA.source m 10 →
      wordPrefix (columnSum f (L-1)) (m+5)=
        ZeroGapASecond.join [14,14,0] m 0 [14,14] →
      ActualResetSuffixData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      ActualResetSuffixData t L m d e f → ResolvedResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      ResolvedResetData t L m d e f → HighCenterResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      HighCenterResetData t L m d e f → CompletedLowNineData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      CompletedLowNineData t L m d e f → HighSevenResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      HighSevenResetData t L m d e f → HighZeroResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      HighZeroResetData t L m d e f → TwelveResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      TwelveResetData t L m d e f → OneResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      OneResetData t L m d e f → FirstHitOneResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      FirstHitOneResetData t L m d e f → FirstHighResetData t L m d e f)) ∧
    (∀ (m : Nat) (e f : Nat → Nat),
      FirstHighResetData t L m d e f → FirstHighPostResetData t L m d e f) := by
  have old := actual_first_hit_uniform_first_high t L d hcan hc hfirst hpal
  refine ⟨old,?_⟩
  intro m e f given
  exact actual_supplied_first_high_post_data t L m d e f given

end Direct196Overflow.AZeroFirstHighCenterBoundary
