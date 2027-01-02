import P196.Direct196Overflow.AZeroMixedWholeGuardedProduct

/-!
SOURCE_ONLY_UNCOMPILED.
The whole-word terminal equation is the old five-step decimal mass balance
and is not claimed as a new obstruction. The new target is the exact account
at every consumed prefix, with a bounded state potential and the original
reset checkpoint. Every counter is a sum of the actual coupled carries.
Both q9 aliases and both center modes remain.
-/
namespace Direct196Overflow.AZeroMixedPrefixChargeBand

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroMixedFiniteTerminalProjection
open Direct196Overflow.AZeroMixedWholeGuardedProduct

set_option autoImplicit false
set_option Elab.async false

def LowerWeight (s : ProductNode) : Nat :=
  16*s.p.low+8*s.h.low+4*s.g.low+2*s.f.low+s.e.low

def UpperWeight (s : ProductNode) : Nat :=
  16*s.p.high+8*s.h.high+4*s.g.high+2*s.f.high+s.e.high

def Potential (s : ProductNode) : Int :=
  (LowerWeight s : Int)-(UpperWeight s : Int)+
    8*(s.h.delay.toNat : Int)+2*(s.f.delay.toNat : Int)

def EndingPattern (s : ProductNode) : Prop :=
  s.p.overflow=0 ∧ s.h.overflow=1 ∧ s.g.overflow=0 ∧
  s.f.overflow=1 ∧ s.e.overflow=0

def CarryFlux (trace : Nat → ProductNode) (n : Nat) : Nat :=
  wordSum (fun u => LowerWeight (trace (u+1))+UpperWeight (trace u)) n

def NetCharge (trace : Nat → ProductNode) (q d : Nat → Nat) (n : Nat) : Int :=
  32*(wordSum q n : Int)-(wordSum d n : Int)-9*(CarryFlux trace n : Int)

private theorem nongrowing_emit_balance
    (s z : State) (a y : Nat) (step : Transition s a z)
    (ending : s.overflow=0) (out : emit s a z.high=y) :
    2*(a : Int)-(y : Int)=
      10*(z.low : Int)-(s.low : Int)+10*(s.high : Int)-(z.high : Int) := by
  have ordinary := congrArg State.low step.2.2.2.2
  change z.low=(a+s.low)/10 at ordinary
  have reflected := step.2.2.2.1
  simp [emit,ending] at out
  omega

private theorem growing_emit_balance
    (s z : State) (a y : Nat) (step : Transition s a z)
    (ending : s.overflow=1) (out : emit s a z.high=y) :
    2*(a : Int)-(y : Int)=
      10*(z.low : Int)-(s.low : Int)+10*(s.high : Int)-(z.high : Int)+
      (z.delay.toNat : Int)-(s.delay.toNat : Int) := by
  have ordinary := congrArg State.low step.2.2.2.2
  change z.low=(a+s.low)/10 at ordinary
  have reflected := step.2.2.2.1
  have delayed := congrArg (fun t : State => t.delay.toNat) step.2.2.2.2
  simp [nextState,ending] at delayed
  simp [emit,ending] at out
  omega

theorem coupled_charge_step
    (s z : ProductNode) (q h g f e d : Nat)
    (endings : EndingPattern s) (cell : ProductCell s z q h g f e d) :
    EndingPattern z ∧
    Potential z+9*((LowerWeight z : Int)+(UpperWeight s : Int))+(d : Int)=
      Potential s+32*(q : Int) := by
  obtain ⟨pEnd,hEnd,gEnd,fEnd,eEnd⟩ := endings
  obtain ⟨pStep,hStep,gStep,fStep,eStep,pOut,hOut,gOut,fOut,eOut,_binary⟩ := cell
  have pBalance := nongrowing_emit_balance s.p z.p q h pStep pEnd pOut
  have hBalance := growing_emit_balance s.h z.h h g hStep hEnd hOut
  have gBalance := nongrowing_emit_balance s.g z.g g f gStep gEnd gOut
  have fBalance := growing_emit_balance s.f z.f f e fStep fEnd fOut
  have eBalance := nongrowing_emit_balance s.e z.e e d eStep eEnd eOut
  have pNext : z.p.overflow=s.p.overflow := congrArg State.overflow pStep.2.2.2.2
  have hNext : z.h.overflow=s.h.overflow := congrArg State.overflow hStep.2.2.2.2
  have gNext : z.g.overflow=s.g.overflow := congrArg State.overflow gStep.2.2.2.2
  have fNext : z.f.overflow=s.f.overflow := congrArg State.overflow fStep.2.2.2.2
  have eNext : z.e.overflow=s.e.overflow := congrArg State.overflow eStep.2.2.2.2
  refine ⟨⟨pNext.trans pEnd,hNext.trans hEnd,gNext.trans gEnd,
    fNext.trans fEnd,eNext.trans eEnd⟩,?_⟩
  dsimp only [Potential,LowerWeight,UpperWeight]
  omega

theorem product_prefix_charge
    (trace : Nat → ProductNode) (q h g f e d : Nat → Nat)
    (origin : trace 0=ProductOrigin) :
    ∀ n, (∀ u, u<n → ProductCell (trace u) (trace (u+1))
      (q u) (h u) (g u) (f u) (e u) (d u)) →
    EndingPattern (trace n) ∧ NetCharge trace q d n=Potential (trace n) := by
  intro n
  induction n with
  | zero =>
      intro _steps
      constructor
      · rw [origin]
        exact ⟨rfl,rfl,rfl,rfl,rfl⟩
      · simp [NetCharge,CarryFlux,wordSum,origin,ProductOrigin,
          Potential,LowerWeight,UpperWeight,initial]
  | succ n ih =>
      intro steps
      have before := ih (fun u hu => steps u (by omega))
      have advance := coupled_charge_step (trace n) (trace (n+1))
        (q n) (h n) (g n) (f n) (e n) (d n)
        before.1 (steps n (Nat.lt_succ_self n))
      refine ⟨advance.1,?_⟩
      have balance := before.2
      have after := advance.2
      simp only [NetCharge,CarryFlux,wordSum] at balance ⊢
      omega

private theorem bounded_potential
    (s : ProductNode) (bounds : ProductBounds s) :
    -31≤Potential s ∧ Potential s≤121 := by
  obtain ⟨pBounds,hBounds,gBounds,fBounds,eBounds⟩ := bounds
  obtain ⟨_pEnd,pLow,pHigh,_pStarted,_pDelay⟩ := pBounds
  obtain ⟨_hEnd,hLow,hHigh,_hStarted,hDelay⟩ := hBounds
  obtain ⟨_gEnd,gLow,gHigh,_gStarted,_gDelay⟩ := gBounds
  obtain ⟨_fEnd,fLow,fHigh,_fStarted,fDelay⟩ := fBounds
  obtain ⟨_eEnd,eLow,eHigh,_eStarted,_eDelay⟩ := eBounds
  have hDelayCap : s.h.delay.toNat≤9 := by
    rcases hDelay with ⟨bad,_⟩ | ⟨_,nonnegative,cap⟩ <;> omega
  have fDelayCap : s.f.delay.toNat≤9 := by
    rcases fDelay with ⟨bad,_⟩ | ⟨_,nonnegative,cap⟩ <;> omega
  dsimp only [Potential,LowerWeight,UpperWeight]
  constructor <;> omega

private theorem inlet_potential
    (s : ProductNode) (inlet : Inlet s.g s.f s.e) (balance : Balance s.h 0) :
    Potential s=11+16*((s.p.low : Int)-(s.p.high : Int)) := by
  obtain ⟨gPorts,_fEnd,fLow,_fCap,fDelay,ePorts⟩ := inlet
  obtain ⟨_gEnd,gLow,gHigh⟩ := gPorts
  obtain ⟨_eEnd,eLow,eHigh⟩ := ePorts
  obtain ⟨_hEnd,_hLow,_hHigh,hBalance⟩ := balance
  dsimp only [Potential,LowerWeight,UpperWeight]
  omega

theorem guarded_prefix_charge_band
    (N m k r j i v tailMode centerMode : Nat)
    (q h g f e d : Nat → Nat)
    (given : CompleteGuardedProductPrefixAt
      N m k r j i v tailMode centerMode q h g f e d) :
    CompleteGuardedProductPrefixAt
      N m k r j i v tailMode centerMode q h g f e d ∧
    (∀ u, u≤k+1 →
      NetCharge (fun a => actualNode N a q h g f e) q d u=
        Potential (actualNode N u q h g f e) ∧
      -31≤NetCharge (fun a => actualNode N a q h g f e) q d u ∧
      NetCharge (fun a => actualNode N a q h g f e) q d u≤121) ∧
    NetCharge (fun a => actualNode N a q h g f e) q d (m+5)=
      11+16*((carry q (m+5) : Int)-(carry q ((N-1)-(m+5)) : Int)) ∧
    (NetCharge (fun a => actualNode N a q h g f e) q d (m+5)= -5 ∨
      NetCharge (fun a => actualNode N a q h g f e) q d (m+5)=11 ∨
      NetCharge (fun a => actualNode N a q h g f e) q d (m+5)=27) := by
  refine ⟨given,?_⟩
  obtain ⟨_rows,_branchWidth,_dEnd,_ePrefix,_fPrefix,_gPrefix,_hPrefix,
    _gAtThree,_gAtFour,_gLowThree,_gLowFour,_gLowFive,
    _gHighThree,_gHighFour,_gHighFive,_hBefore,_hLowAfter,
    gap,_center,_post,_neutral,_firstMixed,suffix,_width,origin,
    _qZero,_hZero,_pLowOne,_pHighOne,_beforeR,_rTail,_rBalance,
    _twelve,_nine,_selected,_history,_uniform,_tailModes,_centerModes,
    bounds,cells,_actualCenter⟩ := given
  have lower := gap.2.1
  have account := product_prefix_charge (fun a => actualNode N a q h g f e)
    q h g f e d origin
  have all : ∀ u, u≤k+1 →
      NetCharge (fun a => actualNode N a q h g f e) q d u=
        Potential (actualNode N u q h g f e) ∧
      -31≤NetCharge (fun a => actualNode N a q h g f e) q d u ∧
      NetCharge (fun a => actualNode N a q h g f e) q d u≤121 := by
    intro u hu
    have identity := (account u (fun a ha => cells a (by omega))).2
    refine ⟨identity,?_⟩
    by_cases zero : u=0
    · subst u
      simp [NetCharge,CarryFlux,wordSum]
    · have control := bounded_potential (actualNode N u q h g f e)
        (bounds u (by omega) hu)
      rw [identity]
      exact control
  obtain ⟨_suffixRows,_room,_ha,_ga,_fa,_ea,inlet,balance,_eFive,_dEleven,
    _oldArms,_highArms⟩ := suffix
  have atReset := inlet_potential (actualNode N (m+5) q h g f e) inlet balance
  have reset :
      NetCharge (fun a => actualNode N a q h g f e) q d (m+5)=
        11+16*((carry q (m+5) : Int)-(carry q ((N-1)-(m+5)) : Int)) := by
    rw [(all (m+5) (by omega)).1]
    simpa only [actualNode,actualState] using atReset
  have pBounds := (bounds (m+5) (by omega) (by omega)).1
  have ordinary := pBounds.2.1
  have reflected := pBounds.2.2.1
  change carry q (m+5)≤1 at ordinary
  change carry q ((N-1)-(m+5))≤1 at reflected
  exact ⟨all,reset,by omega⟩


/-!
The interval -31..121 is only a bound on the five state components.
The original H7 run gives a more precise limitation: a run containing two
steps forces both a fall and a rise in this charge. This rejects a monotone
charge argument on such a run; it does not assert that the retained run has
two steps, exclude a center, or provide a replacement global invariant.
-/
open Direct196Overflow.AZeroMixedRelativeNine

private theorem nine_potential
    (s : ProductNode) (B : Nat)
    (tail : NineTail s.g s.f s.e) (balance : Balance s.h B) :
    Potential s=8*(B : Int)-4+
      16*((s.p.low : Int)-(s.p.high : Int)) := by
  obtain ⟨gPorts,fPorts,fDelay,ePorts⟩ := tail
  obtain ⟨_gEnd,gLow,gHigh⟩ := gPorts
  obtain ⟨_fEnd,fLow,fHigh⟩ := fPorts
  obtain ⟨_eEnd,eLow,eHigh⟩ := ePorts
  obtain ⟨_hEnd,_hLow,_hHigh,hBalance⟩ := balance
  dsimp only [Potential,LowerWeight,UpperWeight]
  omega

/-- Whole original finite prefix first. No new run-length or carry premise
is introduced. The last conclusion is conditional on the SAME selected
run containing its first two steps, not an existence assertion. The retained
exit phase makes monotonicity in either direction equivalent to v=i. -/
theorem guarded_nine_charge_oscillation
    (N m k r j i v tailMode centerMode : Nat)
    (q h g f e d : Nat → Nat)
    (given : CompleteGuardedProductPrefixAt
      N m k r j i v tailMode centerMode q h g f e d) :
    CompleteGuardedProductPrefixAt
      N m k r j i v tailMode centerMode q h g f e d ∧
    (∀ u, i≤u → u≤v →
      NetCharge (fun a => actualNode N a q h g f e) q d u=
        8*(relativeNinePhase 7 (u-i) : Int)-4+
          16*((carry q u : Int)-(carry q ((N-1)-u) : Int))) ∧
    (i+1≤v →
      NetCharge (fun a => actualNode N a q h g f e) q d (i+1)+8≤
        NetCharge (fun a => actualNode N a q h g f e) q d i) ∧
    (i+2≤v →
      NetCharge (fun a => actualNode N a q h g f e) q d (i+1)+8≤
        NetCharge (fun a => actualNode N a q h g f e) q d (i+2) ∧
      (¬ ∀ u, i≤u → u+1≤v →
        NetCharge (fun a => actualNode N a q h g f e) q d (u+1)≤
          NetCharge (fun a => actualNode N a q h g f e) q d u) ∧
      (¬ ∀ u, i≤u → u+1≤v →
        NetCharge (fun a => actualNode N a q h g f e) q d u≤
          NetCharge (fun a => actualNode N a q h g f e) q d (u+1))) ∧
    ((∀ u, i≤u → u+1≤v →
      NetCharge (fun a => actualNode N a q h g f e) q d (u+1)≤
        NetCharge (fun a => actualNode N a q h g f e) q d u) ↔ v=i) ∧
    ((∀ u, i≤u → u+1≤v →
      NetCharge (fun a => actualNode N a q h g f e) q d u≤
        NetCharge (fun a => actualNode N a q h g f e) q d (u+1)) ↔ v=i) := by
  refine ⟨given,?_⟩
  obtain ⟨_rows,_branchWidth,_dEnd,_ePrefix,_fPrefix,_gPrefix,_hPrefix,
    _gAtThree,_gAtFour,_gLowThree,_gLowFour,_gLowFive,
    _gHighThree,_gHighFour,_gHighFive,_hBefore,_hLowAfter,
    gap,_center,_post,_neutral,_firstMixed,_suffix,width,origin,
    _qZero,_hZero,_pLowOne,_pHighOne,_beforeR,_rTail,_rBalance,
    _twelve,_nine,_selected,history,uniform,_tailModes,_centerModes,
    _bounds,cells,_actualCenter⟩ := given
  have lower := gap.2.1
  have pAd : Admissible (N-1) q := gap.1.2.1
  obtain ⟨_bLower,_bUpper,ordered,beforeCenter,inside,lastTail,lastBalance,
    _notNine,_cap,_pCell,_synchronized,_exits⟩ := uniform
  have before : v≤k := by omega
  let C : Nat → Int :=
    fun u => NetCharge (fun a => actualNode N a q h g f e) q d u
  have account := product_prefix_charge (fun a => actualNode N a q h g f e)
    q h g f e d origin
  have exactCharge : ∀ u, i≤u → u≤v →
      C u=8*(relativeNinePhase 7 (u-i) : Int)-4+
        16*((carry q u : Int)-(carry q ((N-1)-u) : Int)) := by
    intro u hi hu
    have controls :
        NineTail (actualState N g u) (actualState N f u)
          (actualState (N+1) e u) ∧
        Balance (actualState (N-1) h u) (relativeNinePhase 7 (u-i)) := by
      by_cases last : u=v
      · subst u
        exact ⟨lastTail,lastBalance⟩
      · obtain ⟨_gNine,_fNine,_eZero,_dZero,tail,balance,_hEquation⟩ :=
          inside u hi (by omega)
        exact ⟨tail,balance⟩
    have total := (account u (fun a ha => cells a (by omega))).2
    have stateValue := nine_potential (actualNode N u q h g f e)
      (relativeNinePhase 7 (u-i)) controls.1 controls.2
    change C u=Potential (actualNode N u q h g f e) at total
    rw [total]
    simpa only [actualNode,actualState] using stateValue
  have bits : ∀ u, u≤v →
      carry q u≤1 ∧ carry q ((N-1)-u)≤1 := by
    intro u hu
    exact ⟨carry_bounded q (N-1) pAd.2.2.1 u (by omega),
      carry_bounded q (N-1) pAd.2.2.1 ((N-1)-u) (by omega)⟩
  have drop : i+1≤v → C (i+1)+8≤C i := by
    intro first
    have startValue := exactCharge i (Nat.le_refl i) ordered
    have nextValue := exactCharge (i+1) (by omega) first
    have startBits := bits i ordered
    have nextBits := bits (i+1) first
    simp [relativeNinePhase] at startValue
    simp [relativeNinePhase,show i+1-i=1 by omega] at nextValue
    omega
  have oscillates : i+2≤v →
      C (i+1)+8≤C (i+2) ∧
      (¬ ∀ u, i≤u → u+1≤v → C (u+1)≤C u) ∧
      (¬ ∀ u, i≤u → u+1≤v → C u≤C (u+1)) := by
    intro two
    have first : i+1≤v := by omega
    have oneValue := exactCharge (i+1) (by omega) first
    have twoValue := exactCharge (i+2) (by omega) two
    have oneBits := bits (i+1) first
    have twoBits := bits (i+2) two
    simp [relativeNinePhase,show i+1-i=1 by omega] at oneValue
    simp [relativeNinePhase,show i+2-i=2 by omega] at twoValue
    have rise : C (i+1)+8≤C (i+2) := by omega
    refine ⟨rise,?_,?_⟩
    · intro decreasing
      have wrong := decreasing (i+1) (by omega) (by omega)
      have same : (i+1)+1=i+2 := by omega
      rw [same] at wrong
      omega
    · intro increasing
      have wrong := increasing i (Nat.le_refl i) first
      have fall := drop first
      omega
  have phase : relativeNinePhase 7 (v-i)=7 := history.1.2.2.1
  have empty_or_two : v=i ∨ i+2≤v := by
    by_cases empty : v=i
    · exact Or.inl empty
    · have notOne : v≠i+1 := by
        intro one
        rw [one,show i+1-i=1 by omega] at phase
        simp [relativeNinePhase] at phase
      exact Or.inr (by omega)
  refine ⟨exactCharge,drop,oscillates,?_,?_⟩
  · constructor
    · intro decreasing
      rcases empty_or_two with empty | two
      · exact empty
      · exact False.elim ((oscillates two).2.1 decreasing)
    · intro empty u hu bound
      omega
  · constructor
    · intro increasing
      rcases empty_or_two with empty | two
      · exact empty
      · exact False.elim ((oscillates two).2.2 increasing)
    · intro empty u hu bound
      omega

end Direct196Overflow.AZeroMixedPrefixChargeBand
