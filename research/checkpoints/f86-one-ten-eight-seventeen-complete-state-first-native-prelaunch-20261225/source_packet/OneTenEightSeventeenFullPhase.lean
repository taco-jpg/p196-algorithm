import OneTenEightSeventeenNinePhase
import NineZeroLowFutureTransition
import ActualAncestorPhaseClosure

namespace P196.Research.OneTenEightSeventeenFullPhase
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.OneTenEightSeventeenNinePhase
open P196.Research.ActualAncestorPhaseClosure
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

def FutureBoundary (q : Nat → Nat) (L i : Nat) : Prop :=
  q i=9 ∧ carry q i=1 ∧
  carry (nextColumns q L) (i+1)=0 ∧
  carry (nextColumns (nextColumns q L) (L+1)) (i+1)=0

private theorem bounded_non_nine (x : Nat)
    (lower : 9≤x) (upper : x≤11) (notNine : x≠9) : x=10 ∨ x=11 := by
  omega

private theorem future_step
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L+1) (nextColumns q L))
    (hi : i+1<L) (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (h : FutureBoundary q L i) (nine : q (i+1)=9) :
    FutureBoundary q L (i+1) ∧
    carry q (L-(i+2))=carry q (L-(i+1)) := by
  obtain ⟨qi,ql,bl,cl⟩ := h
  have step := P196.Research.NineZeroLowFutureTransition.future_nine_zero_next_low_support
    q L i hq hB hi hg hB0 hC0 hsmall qi ql bl cl
  have ports := step.2.2.2.2.2 nine
  exact ⟨⟨nine,step.1,ports.2.2.1,ports.2.2.2.1⟩,ports.2.1⟩

theorem same_complete_two_phase_first_exit
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hWV : W=V+1) (hLW : L=W+1)
    (hGrowA : carry A V=1) (hGrowP : carry P W=1)
    (hAP : ∀ k, k<V+1 → nextColumns A V k=P k)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ k, k<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) k≤9)
    (hPhase : AncestorPhase A V i)
    (hBoundary : NineBoundary P U W L i)
    (hFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L i) :
    ∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        NineBoundary P U W L k ∧ AncestorPhase A V k ∧
        FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L k ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → TripleNine U L k) ∧
      (∀ k, i≤k → k<j → PhaseSwap (P k) (P (k+1))) ∧
      AncestorPhase A V (j+1) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) := by
  let q := nextColumns (nextColumns (nextColumns U L) L) L
  change Admissible L q at hQ
  change Admissible (L+1) (nextColumns q L) at hB
  change carry q L=1 at hcQ
  change carry (nextColumns q L) (L+1)=0 at hcB
  change carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0 at hcC
  change ∀ k, k<L+1 →
    nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) k≤9 at hsmall
  change FutureBoundary q L i at hFuture
  obtain ⟨j,after,room,notNine,states,nines,swaps⟩ :=
    same_one_ten_eight_seventeen_first_exit P U W L i hP hU hT hR
      hLW hGrowP hPU hP0 hcU hcT hcR hBoundary
  have ancestorRoom : j+1<V := by omega
  have ancestors := same_ancestor_phase_propagates A P V i hA hGrowA hAP hPhase
  have futureRun : ∀ n, i+n≤j →
      FutureBoundary q L (i+n) ∧
      carry q (L-((i+n)+1))=carry q (L-(i+1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨hFuture,rfl⟩
    | succ n ih =>
      intro bounded
      have prior := ih (by omega)
      have triple := nines (i+n+1) (by omega) (by omega)
      have nextNine : q (i+n+1)=9 := triple.2.2.2
      have step := future_step q L (i+n) hQ hB (by omega)
        hcQ hcB hcC hsmall prior.1 nextNine
      exact ⟨step.1,step.2.trans prior.2⟩
  have futureAt : ∀ k, i≤k → k≤j →
      FutureBoundary q L k ∧
      carry q (L-(k+1))=carry q (L-(i+1)) := by
    intro k lower upper
    have eq : i+(k-i)=k := by omega
    have result := futureRun (k-i) (by omega)
    simpa only [eq] using result
  have atExit := futureAt j after (Nat.le_refl j)
  obtain ⟨qj,qlj,blj,clj⟩ := atExit.1
  have futureExit := P196.Research.NineZeroLowFutureTransition.future_nine_zero_next_low_support
    q L j hQ hB (by omega) hcQ hcB hcC hsmall qj qlj blj clj
  refine ⟨j,after,ancestorRoom,room,notNine,?_,nines,swaps,
    ancestors (j+1) (by omega) ancestorRoom,
    futureExit.2.1,futureExit.2.2.1,futureExit.2.2.2.1,
    futureExit.2.2.2.2.1,?_⟩
  · intro k lower upper
    have sameFuture := futureAt k lower upper
    exact ⟨states k lower upper,ancestors k lower (by omega),sameFuture.1,sameFuture.2⟩
  · intro phaseA
    obtain ⟨hi,_ps,pl,_ph,ul,tl,rl,uh,th,rh⟩ := states j after (Nat.le_refl j)
    have support := P196.Research.OneTenLow011High100NextPorts.same_one_ten_low011_high100_next_ports
      P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR
      hi phaseA pl ul tl rl uh th rh
    exact bounded_non_nine (U (j+1)) support.2.1 support.2.2.1 notNine

#print axioms same_complete_two_phase_first_exit
end P196.Research.OneTenEightSeventeenFullPhase
