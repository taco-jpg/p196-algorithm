import P196.Direct196Overflow.AZeroMixedReentrantCarry

/-!
Uniform relative-nine propagation on the original physical rows, followed
by the actual H6 return already reached at r+4. The original first-high
prefix is not assumed at a later return. The H9 upper-bound exceptions and
the G17 exit retain their actual reflected ports. Source only; uncompiled.
-/
namespace Direct196Overflow.AZeroMixedRelativeNine

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetHighCenter
open Direct196Overflow.AZeroHighSevenTransfer
open Direct196Overflow.AZeroTwelveHighTransfer
open Direct196Overflow.AZeroFirstHighCenterBoundary
open Direct196Overflow.AZeroMixedCenterActualClockObstruction
open Direct196Overflow.AZeroMixedReentrantCarry

set_option autoImplicit false
set_option Elab.async false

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

private theorem balance_output_upper (h h' : State) (a B y : Nat)
    (ht : Transition h a h') (hb : Balance h B)
    (he : emit h a h'.high=y) : y≤B+10 := by
  obtain ⟨ho,hl,hh,bal⟩ := hb
  have em : (a+h.low)%10+h.delay.toNat=y := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false] using he
  have rem := Nat.mod_lt (a+h.low) (by decide : 0<10)
  omega

private theorem center_balances
    (N k : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d) :
    N=2*(k+1) ∧ g k=14 ∧
      Balance (actualState (N-1) h k) 5 ∧
      Balance (actualState (N-1) h (k+1)) 9 := by
  obtain ⟨width,centers,hCenter,gCenter,fCenter,eCenter,dCenter,
    h18,hLow,hNext,hPrevious,hFollowing,hRef,hRefPrevious,hPorts,
    atCenter,afterCenter,g14,f9,e0,d0,low,balance,noRoom⟩ := center
  have gRoom : k<N := by omega
  have reflected := rows.gAd.2.2.2.1 k gRoom
  have reflectedIndex : N-1-k=k+1 := by omega
  rw [reflectedIndex] at reflected
  have current : g k=14 := by omega
  have lowValue : (actualState (N-1) h k).low=carry h k := rfl
  have highValue : (actualState (N-1) h k).high=1 := hRef
  have nextLow : (actualState (N-1) h (k+1)).low=1 := hPorts.2.1
  have nextHigh : (actualState (N-1) h (k+1)).high=carry h k := hPorts.2.2
  refine ⟨width,current,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · exact rows.hEnd
  · exact hLow
  · omega
  · omega
  · exact rows.hEnd
  · omega
  · omega
  · omega

private theorem off_neutral_p_carries
    (W i : Nat) (q h : Nat → Nat) (cell : PCarryCellAt W i q h)
    (nonzero : h i≠0) (nonneutral : h i≠9) (nonmaximum : h i≠18) :
    q i≠9 ∧ carry q (i+1)=carry q (W-i) := by
  obtain ⟨room,cap,ordinary,outgoing,reflected,inner,forward,backward,
    equation,ports⟩ := cell
  have equal : carry q (i+1)=carry q (W-i) := by
    rcases ports with same | alias
    · exact same
    · exact False.elim (nonneutral alias.1)
  refine ⟨?_,equal⟩
  intro alias
  omega

private theorem actual_synchronized_interval
    (W start stop : Nat) (q h : Nat → Nat) (ha : Admissible W q)
    (ending : carry q W=0)
    (mapping : ∀ j, j<W → nextColumns q W j=h j)
    (room : stop≤W)
    (columns : ∀ i, start≤i → i<stop →
      h i≠0 ∧ h i≠9 ∧ h i≠18) :
    SynchronizedCarryInterval W start stop q h := by
  intro i lower upper
  have cell := actual_p_carry_cell W i q h ha ending mapping (by omega)
  have values := columns i lower upper
  have ports := off_neutral_p_carries W i q h cell values.1 values.2.1 values.2.2
  refine ⟨cell,ports.1,ports.2,?_⟩
  intro nextRoom
  have nextCell := actual_p_carry_cell W (i+1) q h ha ending mapping (by omega)
  have nextValues := columns (i+1) (by omega) nextRoom
  have nextPorts := off_neutral_p_carries W (i+1) q h nextCell
    nextValues.1 nextValues.2.1 nextValues.2.2
  have nextCross : carry q (i+2)=carry q (W-(i+1)) := by
    simpa only [show i+1+1=i+2 by omega] using nextPorts.2
  obtain ⟨_room,_cap,_ordinary,_outgoing,_reflected,_inner,
    _forward,_backward,equation,_ports⟩ := cell
  have reflectedIndex : W-1-i=W-(i+1) := by omega
  rw [reflectedIndex,←ports.2,←nextCross] at equation
  omega

/-- Relative phase; no absolute first-high index is selected. -/
def relativeNinePhase (B n : Nat) : Nat :=
  if n%2=0 then B else 9-B

theorem relative_nine_phase_properties
    (B n : Nat) (lower : 1≤B) (upper : B≤8) :
    1≤relativeNinePhase B n ∧ relativeNinePhase B n≤8 ∧
    (relativeNinePhase B n=B ∨ relativeNinePhase B n=9-B) ∧
    relativeNinePhase B (n+1)=9-relativeNinePhase B n := by
  have rem := Nat.mod_lt n (by decide : 0<2)
  have nextRem := Nat.mod_lt (n+1) (by decide : 0<2)
  by_cases even : n%2=0
  · have nextOdd : (n+1)%2≠0 := by omega
    simp only [relativeNinePhase,even,nextOdd,if_pos,if_neg] <;> omega
  · have nextEven : (n+1)%2=0 := by omega
    simp only [relativeNinePhase,even,nextEven,if_pos,if_neg] <;> omega

/-- The complete actual H9 exception at the upper output boundary. -/
def NineUpperExceptionAt (N i : Nat) (h : Nat → Nat) : Prop :=
  h i=9 ∧ Ports (actualState (N-1) h i) 1 0 1 ∧
  Ports (actualState (N-1) h (i+1)) 1 0 1 ∧
  (actualState (N-1) h (i+1)).delay.toNat=0

private theorem actual_upper_nine_exception
    (N i B : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : i<N-1)
    (balance : Balance (actualState (N-1) h i) B)
    (output : g i=B+10) : NineUpperExceptionAt N i h := by
  have step := actual_transition_full (N-1) h rows.hAd i room
  have emitted := (actual_emit_full (N-1) h rows.hAd i room).trans
    (rows.hMap i (by omega))
  obtain ⟨ho,hl,hh,hbal⟩ := balance
  have cap := step.1
  have bit := step.2.2.1
  have quotient := step.2.2.2.1
  have emission : (h i+(actualState (N-1) h i).low)%10+
      (actualState (N-1) h i).delay.toNat=B+10 := by
    simpa only [emit,ho,Nat.one_ne_zero,if_false,output] using emitted
  have values : h i=9 ∧ (actualState (N-1) h i).low=0 ∧
      (actualState (N-1) h i).high=1 ∧
      (actualState (N-1) h (i+1)).high=1 := by omega
  have nextOverflow :
      (actualState (N-1) h (i+1)).overflow=
        (actualState (N-1) h i).overflow := by
    simpa only [nextState] using congrArg State.overflow step.2.2.2.2
  have nextLow : (actualState (N-1) h (i+1)).low=
      (h i+(actualState (N-1) h i).low)/10 := by
    simpa only [nextState] using congrArg State.low step.2.2.2.2
  have nextDelay : (actualState (N-1) h (i+1)).delay.toNat=
      (h i+(actualState (N-1) h (i+1)).high)%10 := by
    have equation := congrArg (fun v : State => v.delay.toNat) step.2.2.2.2
    simpa [nextState,ho] using equation
  refine ⟨values.1,⟨ho,values.2.1,values.2.2.1⟩,⟨?_,?_,values.2.2.2⟩,?_⟩
  all_goals omega

private theorem actual_bounded_h_column
    (N i B y : Nat) (h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d) (room : i<N-1)
    (balance : Balance (actualState (N-1) h i) B)
    (output : g i=y) (lower : B≤y) (upper : y≤B+9) :
    h i+B=y+9*carry h ((N-1)-i) ∧
    Balance (actualState (N-1) h (i+1)) (y-B) := by
  have step := actual_transition_full (N-1) h rows.hAd i room
  have emitted := (actual_emit_full (N-1) h rows.hAd i room).trans
    (rows.hMap i (by omega))
  have emission : (h i+(actualState (N-1) h i).low)%10+
      (actualState (N-1) h i).delay.toNat=y := by
    simpa only [emit,balance.1,Nat.one_ne_zero,if_false,output] using emitted
  obtain ⟨sameQuotient,_nextEquation⟩ :=
    AZeroNineBalance.bounded_output_balance
      (h i) (actualState (N-1) h (i+1)).high
      (actualState (N-1) h i).low (actualState (N-1) h i).high
      (actualState (N-1) h i).delay.toNat B y
      step.1 step.2.2.1 balance.2.1 step.2.2.2.1 balance.2.2.2
      emission lower upper
  have joined := balance.2.2.2
  have equation : h i+B=y+9*(actualState (N-1) h i).high := by omega
  exact ⟨equation,balance_step _ _ (h i) B y step balance
    (emitted.trans output) lower upper⟩

/-- The exceptional endpoint alternatives are kept as actual conditional
records. In particular no E0/1 G17 state is cast to SeventeenLow. -/
def UniformNineExitAt
    (N j B : Nat) (h g f e d : Nat → Nat) : Prop :=
  (g j=14 ∧ f j=9 ∧ e j=0 ∧ d j=0 ∧
    HighTail (actualState N g (j+1)) (actualState N f (j+1))
      (actualState (N+1) e (j+1)) ∧
    ((B=4 ∧ NineUpperExceptionAt N j h) ∨
     (5≤B ∧ h j+B=14+9*carry h ((N-1)-j) ∧
       Balance (actualState (N-1) h (j+1)) (14-B)))) ∨
  (g j=17 ∧ f j=14 ∧ e j=5 ∧ d j=11 ∧
    Ports (actualState N g (j+1)) 0 1 0 ∧
    (actualState N f (j+1)).overflow=1 ∧
    (actualState N f (j+1)).low=1 ∧
    (actualState N f (j+1)).high≤1 ∧
    (actualState N f (j+1)).delay.toNat=4+(actualState N f (j+1)).high ∧
    Ports (actualState (N+1) e (j+1)) 0 0 1 ∧
    ((B=7 ∧ NineUpperExceptionAt N j h) ∨
     (B=8 ∧ (h j=9 ∨ h j=18) ∧
       h j+8=17+9*carry h ((N-1)-j) ∧
       Balance (actualState (N-1) h (j+1)) 9)))

def UniformRelativeNineAt
    (N start j B : Nat) (q h g f e d : Nat → Nat) : Prop :=
  1≤B ∧ B≤8 ∧ start≤j ∧ 2*j<N ∧
  (∀ i, start≤i → i<j →
    g i=9 ∧ f i=9 ∧ e i=0 ∧ d i=0 ∧
    NineTail (actualState N g i) (actualState N f i)
      (actualState (N+1) e i) ∧
    Balance (actualState (N-1) h i) (relativeNinePhase B (i-start)) ∧
    h i+relativeNinePhase B (i-start)=9+9*carry h ((N-1)-i)) ∧
  NineTail (actualState N g j) (actualState N f j)
    (actualState (N+1) e j) ∧
  Balance (actualState (N-1) h j) (relativeNinePhase B (j-start)) ∧
  g j≠9 ∧ g j≤relativeNinePhase B (j-start)+10 ∧
  PCarryCellAt (N-1) j q h ∧
  SynchronizedCarryInterval (N-1) start j q h ∧
  UniformNineExitAt N j (relativeNinePhase B (j-start)) h g f e d

/-- The existing reverse-first-non9 witness is selected once. All subsequent
phase, F/E transfer and p-carry statements refer to that same witness. -/
theorem actual_uniform_relative_nine
    (N start B : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ i, i<N-1 → nextColumns q (N-1) i=h i)
    (room : 2*start<N) (lower : 1≤B) (upper : B≤8)
    (tail : NineTail (actualState N g start) (actualState N f start)
      (actualState (N+1) e start))
    (balance : Balance (actualState (N-1) h start) B) :
    ∃ j, UniformRelativeNineAt N start j B q h g f e d := by
  obtain ⟨j,sj,jr,_jl,_jh,jn,ninePrefix⟩ :=
    reverse_first_non_nine g N start rows.gAd room tail.1.2.1 tail.1.2.2
  have walk : ∀ n, start+n≤j →
      NineTail (actualState N g (start+n)) (actualState N f (start+n))
        (actualState (N+1) e (start+n)) ∧
      Balance (actualState (N-1) h (start+n)) (relativeNinePhase B n) := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa only [Nat.add_zero,relativeNinePhase,Nat.zero_mod,if_pos rfl]
        using (And.intro tail balance)
    | succ n ih =>
      intro bound
      obtain ⟨previousTail,previousBalance⟩ := ih (by omega)
      have domain : start+n<N-1 := by have := rows.hAd.1; omega
      obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
        physical_steps N (start+n) h g f e d rows domain
      have gn := ninePrefix (start+n) (by omega) (by omega)
      have choices := nine_tail_step _ _ _ _ _ _ _ _ _ _ previousTail
        gt ft et gm fm em (rows.binary (start+n) (by omega))
      have nextTail : NineTail (actualState N g ((start+n)+1))
          (actualState N f ((start+n)+1))
          (actualState (N+1) e ((start+n)+1)) := by
        rcases choices with stay | fourteen | seventeen
        · exact stay.2.2.2.2
        · omega
        · omega
      have phase := relative_nine_phase_properties B n lower upper
      have nextBalance := balance_step _ _ (h (start+n))
        (relativeNinePhase B n) 9 ht previousBalance (hm.trans gn)
        (by omega) (by omega)
      rw [←phase.2.2.2] at nextBalance
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc]
        using (And.intro nextTail nextBalance)
  have join : start+(j-start)=j := by omega
  obtain ⟨atTail,atBalance⟩ := walk (j-start) (by omega)
  rw [join] at atTail atBalance
  have domain : j<N-1 := by have := rows.hAd.1; omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
    physical_steps N j h g f e d rows domain
  have choices := nine_tail_step _ _ _ _ _ _ _ _ _ _ atTail
    gt ft et gm fm em (rows.binary j (by omega))
  have phase := relative_nine_phase_properties B (j-start) lower upper
  have maximum := balance_output_upper _ _ (h j)
    (relativeNinePhase B (j-start)) (g j) ht atBalance hm
  have exit : UniformNineExitAt N j (relativeNinePhase B (j-start))
      h g f e d := by
    rcases choices with stay | fourteen | seventeen
    · exact False.elim (jn stay.1)
    · left
      refine ⟨fourteen.1,fourteen.2.1,fourteen.2.2.1,
        fourteen.2.2.2.1,fourteen.2.2.2.2,?_⟩
      by_cases exceptional : relativeNinePhase B (j-start)=4
      · left
        refine ⟨exceptional,?_⟩
        exact actual_upper_nine_exception N j (relativeNinePhase B (j-start))
          h g f e d rows domain atBalance (by omega)
      · right
        have bounded := actual_bounded_h_column N j
          (relativeNinePhase B (j-start)) 14 h g f e d rows domain
          atBalance fourteen.1 (by omega) (by omega)
        exact ⟨by omega,bounded.1,bounded.2⟩
    · right
      obtain ⟨g17,f14,e5,d11,nextG,nextFO,nextFL,nextFH,nextFD,nextE⟩ := seventeen
      refine ⟨g17,f14,e5,d11,nextG,nextFO,nextFL,nextFH,nextFD,nextE,?_⟩
      by_cases exceptional : relativeNinePhase B (j-start)=7
      · left
        refine ⟨exceptional,?_⟩
        exact actual_upper_nine_exception N j (relativeNinePhase B (j-start))
          h g f e d rows domain atBalance (by omega)
      · right
        have isEight : relativeNinePhase B (j-start)=8 := by omega
        have bounded := actual_bounded_h_column N j
          (relativeNinePhase B (j-start)) 17 h g f e d rows domain
          atBalance g17 (by omega) (by omega)
        have reflected := atBalance.2.2.1
        change carry h ((N-1)-j)≤1 at reflected
        refine ⟨isEight,?_,?_,?_⟩
        · omega
        · omega
        · simpa only [isEight,Nat.reduceSub] using bounded.2
  have fullPrefix : ∀ i, start≤i → i<j →
      g i=9 ∧ f i=9 ∧ e i=0 ∧ d i=0 ∧
      NineTail (actualState N g i) (actualState N f i)
        (actualState (N+1) e i) ∧
      Balance (actualState (N-1) h i) (relativeNinePhase B (i-start)) ∧
      h i+relativeNinePhase B (i-start)=9+9*carry h ((N-1)-i) := by
    intro i si ij
    obtain ⟨ni,bi⟩ := walk (i-start) (by omega)
    have alignment : start+(i-start)=i := by omega
    rw [alignment] at ni bi
    have iRoom : i<N-1 := by omega
    obtain ⟨_ht,gt,ft,et,_hm,gm,fm,em⟩ :=
      physical_steps N i h g f e d rows iRoom
    have gn := ninePrefix i si ij
    have choices := nine_tail_step _ _ _ _ _ _ _ _ _ _ ni
      gt ft et gm fm em (rows.binary i (by omega))
    have coefficients : f i=9 ∧ e i=0 ∧ d i=0 := by
      rcases choices with stay | fourteen | seventeen
      · exact ⟨stay.2.1,stay.2.2.1,stay.2.2.2.1⟩
      · omega
      · omega
    have phaseI := relative_nine_phase_properties B (i-start) lower upper
    have column := actual_bounded_h_column N i
      (relativeNinePhase B (i-start)) 9 h g f e d rows iRoom bi gn
      (by omega) (by omega)
    exact ⟨gn,coefficients.1,coefficients.2.1,coefficients.2.2,ni,bi,column.1⟩
  have synchronized : SynchronizedCarryInterval (N-1) start j q h := by
    apply actual_synchronized_interval (N-1) start j q h pAd pEnd pMap (by omega)
    intro i si ij
    obtain ⟨_g9,_f9,_e0,_d0,_ni,bi,column⟩ := fullPrefix i si ij
    have phaseI := relative_nine_phase_properties B (i-start) lower upper
    have reflected := bi.2.2.1
    change carry h ((N-1)-i)≤1 at reflected
    exact ⟨by omega,by omega,by omega⟩
  exact ⟨j,lower,upper,sj,jr,fullPrefix,atTail,atBalance,jn,maximum,
    actual_p_carry_cell (N-1) j q h pAd pEnd pMap domain,
    synchronized,exit⟩

/-- The H6 corridor carries its original uniform witness first. Its return
at j+2 is strictly before the same H18 center, with the actual LowNine/H6
or HighSeven/H8 fields retained. Neither is cast to the older H5/H7 case. -/
def SixNineContinuationAt
    (N k start j : Nat) (q h g f e d : Nat → Nat) : Prop :=
  UniformRelativeNineAt N start j 6 q h g f e d ∧
  j+2<k ∧ (j-start)%2=0 ∧ relativeNinePhase 6 (j-start)=6 ∧
  g j=14 ∧ f j=9 ∧ e j=0 ∧ d j=0 ∧
  (h j=8 ∨ h j=17) ∧ h j+6=14+9*carry h ((N-1)-j) ∧
  HighTail (actualState N g (j+1)) (actualState N f (j+1))
    (actualState (N+1) e (j+1)) ∧
  Balance (actualState (N-1) h (j+1)) 8 ∧
  SynchronizedCarryInterval (N-1) start (j+2) q h ∧
  PCarryCellAt (N-1) (j+2) q h ∧
  ((g (j+1)=14 ∧ f (j+1)=9 ∧ e (j+1)=0 ∧ d (j+1)=0 ∧
     LowNine (actualState N g (j+2)) (actualState N f (j+2))
       (actualState (N+1) e (j+2)) ∧
     Balance (actualState (N-1) h (j+2)) 6 ∧
     h (j+1)+8=14+9*carry h ((N-1)-(j+1)) ∧
     (h (j+1)=6 ∨ h (j+1)=15)) ∨
   (g (j+1)=16 ∧ f (j+1)=14 ∧ e (j+1)=5 ∧ d (j+1)=11 ∧
     HighSeven (actualState N g (j+2)) (actualState N f (j+2))
       (actualState (N+1) e (j+2)) ∧
     Balance (actualState (N-1) h (j+2)) 8 ∧
     h (j+1)+8=16+9*carry h ((N-1)-(j+1)) ∧
     (h (j+1)=8 ∨ h (j+1)=17)))

theorem actual_six_nine_at_witness
    (N k start j : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ i, i<N-1 → nextColumns q (N-1) i=h i)
    (given : UniformRelativeNineAt N start j 6 q h g f e d) :
    SixNineContinuationAt N k start j q h g f e d := by
  have whole := given
  obtain ⟨width,_gCenter,hCenter,_hAfter⟩ :=
    center_balances N k h g f e d rows center
  obtain ⟨_lower,_upper,sj,jr,ninePrefix,atTail,atBalance,nonNine,
    maximum,_cell,_synchronized,exit⟩ := given
  have phases := relative_nine_phase_properties 6 (j-start)
    (by decide) (by decide)
  have phaseModes : relativeNinePhase 6 (j-start)=6 ∨
      relativeNinePhase 6 (j-start)=3 := by omega
  have fourteen :
      g j=14 ∧ f j=9 ∧ e j=0 ∧ d j=0 ∧
      HighTail (actualState N g (j+1)) (actualState N f (j+1))
        (actualState (N+1) e (j+1)) ∧
      relativeNinePhase 6 (j-start)=6 ∧
      h j+6=14+9*carry h ((N-1)-j) ∧
      Balance (actualState (N-1) h (j+1)) 8 := by
    rcases exit with fourteen | seventeen
    · obtain ⟨g14,f9,e0,d0,high,arms⟩ := fourteen
      rcases arms with exceptional | bounded
      · have impossible := exceptional.1
        omega
      · obtain ⟨phaseLower,column,nextBalance⟩ := bounded
        have phaseSix : relativeNinePhase 6 (j-start)=6 := by omega
        refine ⟨g14,f9,e0,d0,high,phaseSix,?_,?_⟩
        · omega
        · simpa only [phaseSix,Nat.reduceSub] using nextBalance
    · have impossible := seventeen.1
      omega
  obtain ⟨g14,f9,e0,d0,high,phaseSix,column,nextBalance⟩ := fourteen
  have even : (j-start)%2=0 := by
    unfold relativeNinePhase at phaseSix
    split at phaseSix <;> omega
  have balanceSix : Balance (actualState (N-1) h j) 6 := by
    simpa only [phaseSix] using atBalance
  have firstBefore : j<k := by
    have weak : j≤k := by omega
    by_cases equal : j=k
    · have supplied : Balance (actualState (N-1) h k) 6 := by
        simpa only [equal] using balanceSix
      have actualEquation := supplied.2.2.2
      have centerEquation := hCenter.2.2.2
      omega
    · omega
  have nextBefore : j+1<k := by
    have weak : j+1≤k := by omega
    by_cases equal : j+1=k
    · have supplied : Balance (actualState (N-1) h k) 8 := by
        simpa only [equal] using nextBalance
      have actualEquation := supplied.2.2.2
      have centerEquation := hCenter.2.2.2
      omega
    · omega
  have reflected := balanceSix.2.2.1
  change carry h ((N-1)-j)≤1 at reflected
  have hChoices : h j=8 ∨ h j=17 := by omega
  have nextDomain : j+1<N-1 := by omega
  obtain ⟨ht,gt,ft,et,hm,gm,fm,em⟩ :=
    physical_steps N (j+1) h g f e d rows nextDomain
  have nextCases := high_tail_step _ _ _ _ _ _ _ _ _ _ high
    gt ft et gm fm em (rows.binary (j+1) (by omega))
  have after :
      (g (j+1)=14 ∧ f (j+1)=9 ∧ e (j+1)=0 ∧ d (j+1)=0 ∧
       LowNine (actualState N g (j+2)) (actualState N f (j+2))
         (actualState (N+1) e (j+2)) ∧
       Balance (actualState (N-1) h (j+2)) 6 ∧
       h (j+1)+8=14+9*carry h ((N-1)-(j+1)) ∧
       (h (j+1)=6 ∨ h (j+1)=15)) ∨
      (g (j+1)=16 ∧ f (j+1)=14 ∧ e (j+1)=5 ∧ d (j+1)=11 ∧
       HighSeven (actualState N g (j+2)) (actualState N f (j+2))
         (actualState (N+1) e (j+2)) ∧
       Balance (actualState (N-1) h (j+2)) 8 ∧
       h (j+1)+8=16+9*carry h ((N-1)-(j+1)) ∧
       (h (j+1)=8 ∨ h (j+1)=17)) := by
    have reflectedNext := nextBalance.2.2.1
    change carry h ((N-1)-(j+1))≤1 at reflectedNext
    rcases nextCases with low | seven
    · obtain ⟨nextG,nextF,nextE,nextD,returned⟩ := low
      have bounded := actual_bounded_h_column N (j+1) 8 14
        h g f e d rows nextDomain nextBalance nextG (by decide) (by decide)
      have sameIndex : (j+1)+1=j+2 := by omega
      left
      refine ⟨nextG,nextF,nextE,nextD,?_,?_,bounded.1,?_⟩
      · simpa only [sameIndex] using returned
      · simpa only [sameIndex,Nat.reduceSub] using bounded.2
      · have actualEquation := bounded.1
        omega
    · obtain ⟨nextG,nextF,nextE,nextD,returned⟩ := seven
      have bounded := actual_bounded_h_column N (j+1) 8 16
        h g f e d rows nextDomain nextBalance nextG (by decide) (by decide)
      have sameIndex : (j+1)+1=j+2 := by omega
      right
      refine ⟨nextG,nextF,nextE,nextD,?_,?_,bounded.1,?_⟩
      · simpa only [sameIndex] using returned
      · simpa only [sameIndex,Nat.reduceSub] using bounded.2
      · have actualEquation := bounded.1
        omega
  have returnedBefore : j+2<k := by
    have weak : j+2≤k := by omega
    by_cases equal : j+2=k
    · rcases after with low | seven
      · obtain ⟨_g,_f,_e,_d,_tail,returned,_column,_values⟩ := low
        have supplied : Balance (actualState (N-1) h k) 6 := by
          simpa only [equal] using returned
        have actualEquation := supplied.2.2.2
        have centerEquation := hCenter.2.2.2
        omega
      · obtain ⟨_g,_f,_e,_d,_tail,returned,_column,_values⟩ := seven
        have supplied : Balance (actualState (N-1) h k) 8 := by
          simpa only [equal] using returned
        have actualEquation := supplied.2.2.2
        have centerEquation := hCenter.2.2.2
        omega
    · omega
  have nextHChoices : h (j+1)=6 ∨ h (j+1)=15 ∨
      h (j+1)=8 ∨ h (j+1)=17 := by
    rcases after with low | seven
    · obtain ⟨_g,_f,_e,_d,_tail,_balance,_column,values⟩ := low
      omega
    · obtain ⟨_g,_f,_e,_d,_tail,_balance,_column,values⟩ := seven
      omega
  have synchronized : SynchronizedCarryInterval (N-1) start (j+2) q h := by
    apply actual_synchronized_interval (N-1) start (j+2) q h
      pAd pEnd pMap (by omega)
    intro i si ij
    by_cases earlier : i<j
    · obtain ⟨_g9,_f9,_e0,_d0,_tail,bi,equation⟩ := ninePrefix i si earlier
      have phaseI := relative_nine_phase_properties 6 (i-start)
        (by decide) (by decide)
      have bit := bi.2.2.1
      change carry h ((N-1)-i)≤1 at bit
      exact ⟨by omega,by omega,by omega⟩
    · by_cases same : i=j
      · subst i
        exact ⟨by omega,by omega,by omega⟩
      · have next : i=j+1 := by omega
        subst i
        exact ⟨by omega,by omega,by omega⟩
  exact ⟨whole,returnedBefore,even,phaseSix,g14,f9,e0,d0,hChoices,column,
    high,nextBalance,synchronized,
    actual_p_carry_cell (N-1) (j+2) q h pAd pEnd pMap (by omega),after⟩

theorem actual_six_nine_return
    (N k start : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ i, i<N-1 → nextColumns q (N-1) i=h i)
    (room : 2*start<N)
    (tail : NineTail (actualState N g start) (actualState N f start)
      (actualState (N+1) e start))
    (balance : Balance (actualState (N-1) h start) 6) :
    ∃ j, SixNineContinuationAt N k start j q h g f e d := by
  obtain ⟨j,atWitness⟩ := actual_uniform_relative_nine N start 6
    q h g f e d rows pAd pEnd pMap room (by decide) (by decide) tail balance
  exact ⟨j,actual_six_nine_at_witness N k start j q h g f e d
    rows center pAd pEnd pMap atWitness⟩

/-- The two actual branch triggers are explicit. Whole TwelveHighComplete
retains the OneLow/H7 sibling, and whole RelativeHighZeroReturn retains
the H9 g=9 and g=16 siblings. -/
def RelativeTwelveNineAt
    (N k r : Nat) (q h g f e d : Nat → Nat) : Prop :=
  RelativeHighZeroReturn N k r h g f e d ∧
  (g (r+1)=12 →
    TwelveHighCompleteAt N (r+2) h g f e d ∧
    (g (r+3)=9 →
      ∃ j, SixNineContinuationAt N k (r+4) j q h g f e d))

theorem actual_relative_twelve_nine
    (N k r : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (pMap : ∀ i, i<N-1 → nextColumns q (N-1) i=h i)
    (given : RelativeHighZeroReturn N k r h g f e d) :
    RelativeTwelveNineAt N k r q h g f e d := by
  refine ⟨given,?_⟩
  intro twelve
  obtain ⟨_advanced,_before,_g9,_f0,_e0,_d0,_fHigh,next⟩ := given
  have completeAt := next.2 twelve
  have complete : TwelveHighCompleteAt N (r+2) h g f e d := by
    simpa only [show (r+1)+1=r+2 by omega] using completeAt
  refine ⟨complete,?_⟩
  intro nine
  have six : SixLowNextAt N (r+3) h g f e d := by
    simpa only [show (r+2)+1=r+3 by omega] using complete.2
  obtain ⟨_sixTail,_sixBalance,_sixRoom,_centers,arms⟩ := six
  rcases arms with nineArm | oneLowArm
  · obtain ⟨_g9,_f9,_e5,_d11,_fHigh,tail,balance,room⟩ := nineArm
    have sameIndex : (r+3)+1=r+4 := by omega
    have actualTail : NineTail (actualState N g (r+4))
        (actualState N f (r+4)) (actualState (N+1) e (r+4)) := by
      simpa only [sameIndex] using tail
    have actualBalance : Balance (actualState (N-1) h (r+4)) 6 := by
      simpa only [sameIndex] using balance
    have actualRoom : 2*(r+4)<N := by
      simpa only [sameIndex] using room
    exact actual_six_nine_return N k (r+4) q h g f e d rows center
      pAd pEnd pMap actualRoom actualTail actualBalance
  · have impossible := oneLowArm.1
    omega

/-- Whole original A16, including both p-center values, the actual clock,
first-hit history and every unhandled control, is retained first. -/
def OriginalMixedRelativeNineAt
    (t L m k : Nat) (d e f g h p : Nat → Nat) : Prop :=
  let W := (L-1)-1
  let q := columnSum p W
  let H := columnSum h W
  let G := columnSum g (L-1)
  let F := columnSum f (L-1)
  let E := columnSum e L
  let D := columnSum d L
  OriginalMixedReentrantAt t L m k d e f g h p ∧
  (∀ r, r<k →
    HighZeroTail (actualState (L-1) G r) (actualState (L-1) F r)
      (actualState L E r) →
    Balance (actualState W H r) 0 →
    RelativeTwelveNineAt (L-1) k r q H G F E D)

theorem actual_mixed_relative_nine
    (t L m k : Nat) (d e f g h p : Nat → Nat)
    (given : OriginalMixedCenterAt t L m k d e f g h p) :
    OriginalMixedRelativeNineAt t L m k d e f g h p := by
  have old := actual_mixed_reentrant_carries t L m k d e f g h p given
  obtain ⟨_pCan,_hCan,_head,pEnd,_digits,pMap,pAd,_rest⟩ := given.older
  refine ⟨old,?_⟩
  intro r before tail balance
  have returned := actual_relative_high_zero_return (L-1) k r
    (columnSum h ((L-1)-1)) (columnSum g (L-1)) (columnSum f (L-1))
    (columnSum e L) (columnSum d L) given.post.1 given.center before tail balance
  exact actual_relative_twelve_nine (L-1) k r
    (columnSum p ((L-1)-1)) (columnSum h ((L-1)-1))
    (columnSum g (L-1)) (columnSum f (L-1)) (columnSum e L) (columnSum d L)
    given.post.1 given.center pAd pEnd pMap returned

end Direct196Overflow.AZeroMixedRelativeNine
