import P196.Direct196Overflow.AZeroMixedReturnTerminalScope
import P196.Direct196Overflow.AZeroFullColumns
import P196.Direct196Overflow.AZeroTwelveHighTransfer

/-!
SOURCE_ONLY_UNCOMPILED.
Exact five-row projection for one bounded finite-state diagnostic. The graph
uses only the original Transition/emit/Terminal definitions. It retains every
p=9 edge. It is a necessary-condition overapproximation, not a realization
theorem, a new actual196 row, or a proof that the four H7 cases are impossible.
-/
namespace Direct196Overflow.AZeroMixedFiniteTerminalProjection

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetHighCenter
open Direct196Overflow.AZeroTwelveHighTransfer
open Direct196Overflow.AZeroFirstHighCenterBoundary
open Direct196Overflow.AZeroFirstHighHPredecessor
open Direct196Overflow.AZeroMixedCenterActualClockObstruction
open Direct196Overflow.AZeroMixedReentrantCarry
open Direct196Overflow.AZeroMixedReturnAlias
open Direct196Overflow.AZeroMixedReturnTerminalScope

set_option autoImplicit false
set_option Elab.async false

structure ProductNode where
  p : State
  h : State
  g : State
  f : State
  e : State
  deriving DecidableEq, Repr

def actualNode (N i : Nat) (q h g f e : Nat → Nat) : ProductNode :=
  ⟨actualState (N-1) q i,actualState (N-1) h i,
    actualState N g i,actualState N f i,actualState (N+1) e i⟩

def StateBounds (ending : Nat) (s : State) : Prop :=
  s.overflow=ending ∧ s.low≤1 ∧ s.high≤1 ∧ s.started=true ∧
  ((ending=0 ∧ s.delay = -1) ∨
    (ending=1 ∧ 0≤s.delay ∧ s.delay≤9))

def ProductBounds (s : ProductNode) : Prop :=
  StateBounds 0 s.p ∧ StateBounds 1 s.h ∧ StateBounds 0 s.g ∧
  StateBounds 1 s.f ∧ StateBounds 0 s.e

/-- Every genuine cell is retained, including the two neutral p9 carry modes. -/
def ProductCell (s z : ProductNode) (q h g f e d : Nat) : Prop :=
  Transition s.p q z.p ∧ Transition s.h h z.h ∧
  Transition s.g g z.g ∧ Transition s.f f z.f ∧ Transition s.e e z.e ∧
  emit s.p q z.p.high=h ∧ emit s.h h z.h.high=g ∧
  emit s.g g z.g.high=f ∧ emit s.f f z.f.high=e ∧
  emit s.e e z.e.high=d ∧ (d=0 ∨ d=11)

def ProductStep (s z : ProductNode) : Prop :=
  ∃ q h g f e d, ProductCell s z q h g f e d

def H7Start (s : ProductNode) : Prop :=
  (HighTail s.g s.f s.e ∨ SixLowTail s.g s.f s.e) ∧ Balance s.h 7

/-- The two-position true center, with the original staggered widths.
The last clause is the actual E-center emission to the D-center zero. -/
def CenterBlock (s z : ProductNode) (bit : Nat) : Prop :=
  bit≤1 ∧ s.p.low=1 ∧ s.p.high=bit ∧
  Terminal s.p (some (8+10*bit)) ∧ Terminal s.h (some 18) ∧
  Balance s.h 5 ∧ Balance z.h 9 ∧
  Ports z.h 1 1 s.h.low ∧ z.h.delay.toNat=8+s.h.low ∧
  (∃ e d, ProductCell s z (8+10*bit) 18 14 9 e d) ∧
  Terminal z.g none ∧ Terminal z.f none ∧ Terminal z.e (some 0) ∧
  emit z.e 0 z.e.low=0

private theorem actual_state_bounds
    (W i ending : Nat) (q : Nat → Nat) (ad : Admissible W q)
    (endCarry : carry q W=ending) (mode : ending=0 ∨ ending=1)
    (positive : 0<i) (room : i<W) :
    StateBounds ending (actualState W q i) := by
  have low := carry_bounded q W ad.2.2.1 i (by omega)
  have high := carry_bounded q W ad.2.2.1 (W-i) (by omega)
  have reflected : W-i<W := by omega
  have digit : extended q W (W-i)<10 := by
    simpa only [extended,if_pos reflected,output] using
      (Nat.mod_lt (q (W-i)+carry q (W-i)) (by decide : 0<10))
  refine ⟨endCarry,low,high,by simp [actualState,positive],?_⟩
  rcases mode with zero | one
  · exact Or.inl ⟨zero,by simp [actualState,endCarry,zero]⟩
  · have delay : (actualState W q i).delay=Int.ofNat (extended q W (W-i)) := by
      simp [actualState,endCarry,one]
    refine Or.inr ⟨one,?_,?_⟩
    · rw [delay]
      omega
    · rw [delay]
      omega

theorem actual_product_bounds
    (N i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (pAd : Admissible (N-1) q) (pEnd : carry q (N-1)=0)
    (positive : 0<i) (room : i<N-1) :
    ProductBounds (actualNode N i q h g f e) := by
  exact ⟨actual_state_bounds (N-1) i 0 q pAd pEnd (Or.inl rfl) positive room,
    actual_state_bounds (N-1) i 1 h rows.hAd rows.hEnd (Or.inr rfl) positive room,
    actual_state_bounds N i 0 g rows.gAd rows.gEnd (Or.inl rfl) positive (by omega),
    actual_state_bounds N i 1 f rows.fAd rows.fEnd (Or.inr rfl) positive (by omega),
    actual_state_bounds (N+1) i 0 e rows.eAd rows.eEnd (Or.inl rfl) positive (by omega)⟩

theorem actual_product_cell
    (N i : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (pAd : Admissible (N-1) q)
    (pMap : ∀ u, u<N-1 → nextColumns q (N-1) u=h u)
    (room : i<N-1) :
    ProductCell (actualNode N i q h g f e)
      (actualNode N (i+1) q h g f e) (q i) (h i) (g i) (f i) (e i) (d i) := by
  exact ⟨actual_transition_full _ _ pAd i room,
    actual_transition_full _ _ rows.hAd i room,
    actual_transition_full _ _ rows.gAd i (by omega),
    actual_transition_full _ _ rows.fAd i (by omega),
    actual_transition_full _ _ rows.eAd i (by omega),
    (actual_emit_full _ _ pAd i room).trans (pMap i room),
    (actual_emit_full _ _ rows.hAd i room).trans (rows.hMap i (by omega)),
    (actual_emit_full _ _ rows.gAd i (by omega)).trans (rows.gMap i (by omega)),
    (actual_emit_full _ _ rows.fAd i (by omega)).trans (rows.fMap i (by omega)),
    (actual_emit_full _ _ rows.eAd i (by omega)).trans (rows.eMap i (by omega)),
    rows.binary i (by omega)⟩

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

theorem actual_product_center
    (N k : Nat) (q h g f e d : Nat → Nat)
    (rows : PhysicalSuffix N h g f e d)
    (center : FirstHighEvenCenterAt N k h g f e d)
    (older : HCenterPreviousAt N k q h) :
    CenterBlock (actualNode N k q h g f e)
      (actualNode N (k+1) q h g f e) (carry q (k+1)) := by
  obtain ⟨_width,gCurrent,hBalance,hAfterBalance⟩ :=
    center_balances N k h g f e d rows center
  obtain ⟨width,centers,hInput,gInput,fInput,eInput,_dInput,
    hEighteen,_hLow,_hNext,_hPrevious,_hFollowing,_hRef,_hRefPrevious,hPorts,
    _atCenter,afterCenter,_gFourteen,fNine,eZero,dZero,_low,_balance,_noRoom⟩ := center
  obtain ⟨_widthP,pAd,_pEnd,pMap,_accepts,pTerminal,incoming,outCap,
    pValue,pInput,_previous⟩ := older
  have hHalf : (N-1)/2=k := by omega
  have gHalf : N/2=k+1 := by omega
  have eHalf : (N+1)/2=k+1 := by omega
  obtain ⟨hTerminal,gTerminal,fTerminal,eTerminal⟩ := centers
  rw [hHalf,hInput] at hTerminal
  rw [gHalf,gInput] at gTerminal
  rw [gHalf,fInput] at fTerminal
  rw [eHalf,eInput] at eTerminal
  rw [hHalf,pInput] at pTerminal
  have fReflected := rows.fAd.2.2.2.1 k (by omega)
  have reflectedIndex : N-1-k=k+1 := by omega
  rw [reflectedIndex] at fReflected
  have fCurrent : f k=9 := by omega
  have cell := actual_product_cell N k q h g f e d rows pAd pMap (by omega)
  rw [pValue,hEighteen,gCurrent,fCurrent] at cell
  have eMap := (actual_emit_full (N+1) e rows.eAd (k+1) (by omega)).trans
    (rows.eMap (k+1) (by omega))
  change emit (actualState (N+1) e (k+1)) (e (k+1))
    (carry e ((N+1)-((k+1)+1)))=d (k+1) at eMap
  rw [eZero,dZero,show (N+1)-((k+1)+1)=k+1 by omega] at eMap
  refine ⟨outCap,incoming,?_,pTerminal,hTerminal,hBalance,hAfterBalance,
    hPorts,afterCenter,⟨e k,d k,cell⟩,gTerminal,fTerminal,eTerminal,eMap⟩
  change carry q ((N-1)-k)=carry q (k+1)
  rw [show (N-1)-k=k+1 by omega]

/-- An interval of the existing actual rows, not a new traversal.
The original guarded case is retained first; the start is determined by its
same uniform v and existing tail tag. -/
def OriginalH7ProductPathAt
    (tailMode centerMode t L m k r j i v : Nat)
    (d e f g h p : Nat → Nat) : Prop :=
  let N := L-1
  let W := N-1
  let q := columnSum p W
  let H := columnSum h W
  let G := columnSum g N
  let F := columnSum f N
  let E := columnSum e L
  let D := columnSum d L
  let start := if tailMode=0 then v+1 else v+2
  ActualH7CenterCaseAt tailMode centerMode t L m k r j i v d e f g h p ∧
  0<start ∧ start<k ∧ H7Start (actualNode N start q H G F E) ∧
  (∀ u, start≤u → u≤k+1 → ProductBounds (actualNode N u q H G F E)) ∧
  (∀ u, start≤u → u≤k →
    ProductCell (actualNode N u q H G F E) (actualNode N (u+1) q H G F E)
      (q u) (H u) (G u) (F u) (E u) (D u)) ∧
  CenterBlock (actualNode N k q H G F E)
    (actualNode N (k+1) q H G F E) centerMode

theorem actual_original_h7_product_path
    (tailMode centerMode t L m k r j i v : Nat)
    (d e f g h p : Nat → Nat)
    (given : ActualH7CenterCaseAt tailMode centerMode t L m k r j i v d e f g h p) :
    OriginalH7ProductPathAt tailMode centerMode t L m k r j i v d e f g h p := by
  let N := L-1
  let W := N-1
  let q := columnSum p W
  let H := columnSum h W
  let G := columnSum g N
  let F := columnSum f N
  let E := columnSum e L
  let D := columnSum d L
  let start := if tailMode=0 then v+1 else v+2
  have guarded := given.1
  have original : OriginalMixedCenterAt t L m k d e f g h p := guarded.1.1
  have rows : PhysicalSuffix N H G F E D := original.post.1
  have older : HCenterPreviousAt N k q H := original.gap.1
  obtain ⟨width,pAd,pEnd,pMap,_remaining⟩ := older
  have kPositive : 0<k := by
    have lower := original.gap.2.1
    omega
  have startPositive : 0<start := by
    by_cases zero : tailMode=0
    · simp only [start,if_pos zero]
      omega
    · simp only [start,if_neg zero]
      omega
  have startControl : start<k ∧ H7Start (actualNode N start q H G F E) := by
    rcases given.2.1 with high | six
    · obtain ⟨_gFourteen,before,_equation,tail,balance,_rest⟩ := high.2.1
      have selected : start=v+1 := by simp only [start,if_pos high.1]
      rw [selected]
      exact ⟨before,Or.inl tail,balance⟩
    · have nonzero : tailMode≠0 := by have one := six.1; omega
      have selected : start=v+2 := by simp only [start,if_neg nonzero]
      obtain ⟨_gSeventeen,_nextBefore,before,_exception,advance,_rest⟩ := six.2.1
      obtain ⟨_upper,_negative,_afterBefore,_gSix,_fFourteen,_eTen,_dZero,
        _hSixteen,_fRef,tail,balance,_cells⟩ := advance
      have nextIndex : (v+1)+1=v+2 := by omega
      have supplied : H7Start (actualNode N (v+2) q H G F E) := by
        exact ⟨Or.inr (by simpa only [nextIndex] using tail),
          by simpa only [nextIndex] using balance⟩
      simpa only [selected] using (And.intro before supplied)
  have centerCarry : carry q (k+1)=centerMode := by
    rcases given.2.2 with eight | eighteen
    · have mode := eight.1
      have bit := eight.2.2
      omega
    · have mode := eighteen.1
      have bit := eighteen.2.2
      omega
  have center : CenterBlock (actualNode N k q H G F E)
      (actualNode N (k+1) q H G F E) centerMode := by
    have supplied := actual_product_center N k q H G F E D rows
      original.center original.gap.1
    simpa only [centerCarry] using supplied
  change ActualH7CenterCaseAt tailMode centerMode t L m k r j i v d e f g h p ∧
    0<start ∧ start<k ∧ H7Start (actualNode N start q H G F E) ∧
    (∀ u, start≤u → u≤k+1 → ProductBounds (actualNode N u q H G F E)) ∧
    (∀ u, start≤u → u≤k →
      ProductCell (actualNode N u q H G F E) (actualNode N (u+1) q H G F E)
        (q u) (H u) (G u) (F u) (E u) (D u)) ∧
    CenterBlock (actualNode N k q H G F E)
      (actualNode N (k+1) q H G F E) centerMode
  refine ⟨given,startPositive,startControl.1,startControl.2,?_,?_,center⟩
  · intro u lower upper
    exact actual_product_bounds N u q H G F E D rows pAd pEnd
      (by omega) (by omega)
  · intro u lower upper
    exact actual_product_cell N u q H G F E D rows pAd pMap (by omega)

end Direct196Overflow.AZeroMixedFiniteTerminalProjection
