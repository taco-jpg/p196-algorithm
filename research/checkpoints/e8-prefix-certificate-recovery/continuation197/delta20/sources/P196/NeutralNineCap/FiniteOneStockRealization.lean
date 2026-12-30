import P196.NeutralNineCap.OneStockReserve
import P196.NeutralNineCap.AlternatingOneStockReserve
import Lean.PrivateName

/-! The SAME original row through the first loss of two reset cells.
Only strict-prefix reserve bounds are used to perform transitions.
The final row remains physical and exactly mirrored, even when its stock
is zero or one. Its actual carry is not identified with the cap clock. -/
namespace NeutralNineCap.FiniteOneStockRealization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Agent3
open NeutralNineCap.UnboundedTrimActualRows
open NeutralNineCap.OneStockReserve
open NeutralNineCap.AlternatingOneStockReserve
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "originalFiniteStockSameWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.OneStockReserve
    `NeutralNineCap.OneStockReserve.same_width))
macro "originalFiniteStockSameColumns" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.OneStockReserve
    `NeutralNineCap.OneStockReserve.same_next_columns))
macro "originalFiniteStockMirrorClock" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.OneStockReserve
    `NeutralNineCap.OneStockReserve.mirror_actual_clock))

/-- Reserve strictly before T suffices to realize every state through T.
The cap still fits in the final physical width. Two reset cells and the
actual/computed carry equality are concluded only for times below T. -/
theorem finite_original_single_stock_realization
    (B : Nat→List Nat) (c : Nat→Nat) (m0 T : Nat)
    (hphase0 : c 0=6 ∨ c 0=12)
    (hstep : ∀ t,Charge.step (c t) (B t)=(c (t+1),B (t+1)))
    (hm0 : 2≤m0)
    (hAd0 : Admissible (2*(B 0).length+m0)
      (mirrorRow (B 0) (c 0) m0))
    (hreserve : ∀ t,t<T→
      reserveDemand B (fun i=>capClock (c i) (B i)) t≤m0) :
    let g:=fun i=>capClock (c i) (B i)
    let W0:=2*(B 0).length+m0
    let q0:=mirrorRow (B 0) (c 0) m0
    ∀ t,t≤T→
      let S:=iterPairs q0 W0 t
      let W:=W0+growthPrefix g t
      let m:=W-2*(B t).length
      S.1=W ∧ (c t=6 ∨ c t=12) ∧
      2*(B t).length+m=W ∧ Admissible W S.2 ∧
      (∀ i,i<W→S.2 i=mirrorRow (B t) (c t) m i) ∧
      (t<T→2≤m ∧ carry S.2 W=g t) := by
  let g:=fun i=>capClock (c i) (B i)
  let W0:=2*(B 0).length+m0
  let q0:=mirrorRow (B 0) (c 0) m0
  let W:=fun t=>W0+growthPrefix g t
  let m:=fun t=>W t-2*(B t).length
  change ∀ t,t<T→reserveDemand B g t≤m0 at hreserve
  change ∀ t,t≤T→(iterPairs q0 W0 t).1=W t ∧
    (c t=6 ∨ c t=12) ∧ 2*(B t).length+m t=W t ∧
    Admissible (W t) (iterPairs q0 W0 t).2 ∧
    (∀ i,i<W t→(iterPairs q0 W0 t).2 i=
      mirrorRow (B t) (c t) (m t) i) ∧
    (t<T→2≤m t ∧ carry (iterPairs q0 W0 t).2 (W t)=g t)
  have hbudget (t : Nat) (ht : t<T) : 2*(B t).length+2≤W t := by
    have hb:=hreserve t ht
    dsimp only [reserveDemand] at hb
    dsimp only [W,W0]
    omega
  have hprotected (t : Nat) (ht : t<T) : 2≤m t := by
    have hb:=hbudget t ht
    dsimp only [m]
    omega
  have hm0eq : m0=m 0 := by
    dsimp only [m,W,W0,growthPrefix]
    omega
  have hstates : ∀ t,t≤T→(iterPairs q0 W0 t).1=W t ∧
      (c t=6 ∨ c t=12) ∧ 2*(B t).length+m t=W t ∧
      (∀ i,i<W t→(iterPairs q0 W0 t).2 i=
        mirrorRow (B t) (c t) (m t) i) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨rfl,hphase0,?_,?_⟩
      · dsimp only [m,W,W0,growthPrefix]
        omega
      · intro i _
        change mirrorRow (B 0) (c 0) m0 i=
          mirrorRow (B 0) (c 0) (m 0) i
        rw [hm0eq]
    | succ t ih =>
      intro hle
      have ht : t<T := by omega
      obtain ⟨hprevW,hphase,htotal,heq⟩:=ih (by omega)
      let Q:=(iterPairs q0 W0 t).2
      let R:=mirrorRow (B t) (c t) (m t)
      have hAQ : Admissible (W t) Q := by
        simpa only [hprevW] using
          CarryHistory.iterPairs_admissible q0 W0 t hAd0
      have hAR : Admissible (2*(B t).length+m t) R := by
        simpa only [htotal] using
          NormalizationBridge.admissible_congr (W t) Q R hAQ heq
      have hcg : carry R (W t)=g t := by
        simpa only [htotal] using
          originalFiniteStockMirrorClock (B t) (c t) (m t)
            hAR hphase (hprotected t ht)
      obtain ⟨_,hphase',hw,hlen,_,_,_,_,he⟩:=
        one_stock_transfer (B t) (c t) (m t)
          hphase (hprotected t ht) hAR
      have hWnext : W (t+1)=W t+g t := by
        dsimp only [W]
        rw [growthPrefix]
        omega
      have hphaseNext : c (t+1)=6 ∨ c (t+1)=12 := by
        simpa only [hstep t] using hphase'
      have hlenNext : (B (t+1)).length≤(B t).length+1 := by
        simpa only [hstep t] using hlen
      have hfitNext : 2*(B (t+1)).length≤W (t+1) := by
        have hb:=hbudget t ht
        rw [hWnext]
        omega
      have htotalNext : 2*(B (t+1)).length+m (t+1)=W (t+1) := by
        dsimp only [m]
        omega
      have hwAtW : nextWidth R (W t)=W t+carry R (W t) := by
        simpa only [htotal] using hw
      have hwCanonical : nextWidth R (W t)=W (t+1) := by
        rw [hcg,←hWnext] at hwAtW
        exact hwAtW
      have heAtW : ∀ i,i<W t+carry R (W t)→
          nextColumns R (W t) i=mirrorRow (B (t+1)) (c (t+1))
            (W t+carry R (W t)-2*(B (t+1)).length) i := by
        simpa only [hstep t,htotal] using he
      have heCanonical : ∀ i,i<W (t+1)→
          nextColumns R (W t) i=
            mirrorRow (B (t+1)) (c (t+1)) (m (t+1)) i := by
        rw [hcg,←hWnext] at heAtW
        exact heAtW
      have hwActual : nextWidth Q (W t)=W (t+1):=
        (originalFiniteStockSameWidth (W t) Q R heq).trans hwCanonical
      refine ⟨?_,hphaseNext,htotalNext,?_⟩
      · change nextWidth Q (iterPairs q0 W0 t).1=W (t+1)
        rw [hprevW]
        exact hwActual
      · intro i hi
        change nextColumns Q (iterPairs q0 W0 t).1 i=_
        rw [hprevW]
        exact (originalFiniteStockSameColumns (W t) Q R hAQ.1 heq i
          (by rw [hwActual]; exact hi)).trans (heCanonical i hi)
  intro t hle
  obtain ⟨hwidth,hphase,htotal,heq⟩:=hstates t hle
  let Q:=(iterPairs q0 W0 t).2
  let R:=mirrorRow (B t) (c t) (m t)
  have hAQ : Admissible (W t) Q := by
    simpa only [hwidth] using CarryHistory.iterPairs_admissible q0 W0 t hAd0
  refine ⟨hwidth,hphase,htotal,hAQ,heq,?_⟩
  intro ht
  have hAR : Admissible (2*(B t).length+m t) R := by
    simpa only [htotal] using
      NormalizationBridge.admissible_congr (W t) Q R hAQ heq
  have hcg : carry R (W t)=g t := by
    simpa only [htotal] using
      originalFiniteStockMirrorClock (B t) (c t) (m t)
        hAR hphase (hprotected t ht)
  have hactual : carry Q (W t)=g t:=
    (carry_congr_upto Q R (W t) heq (W t) (Nat.le_refl _)).trans hcg
  exact ⟨hprotected t ht,hactual⟩

private theorem first_bad_prefix (P : Nat→Prop) (hbad : ∃ n,¬P n) :
    ∃ T,¬P T ∧ ∀ t,t<T→P t := by
  classical
  have hbounded : ∀ n,(∃ t,t≤n ∧ ¬P t)→
      ∃ T,T≤n ∧ ¬P T ∧ ∀ t,t<T→P t := by
    intro n
    induction n with
    | zero =>
      rintro ⟨t,ht,hp⟩
      have he : t=0 := by omega
      subst t
      exact ⟨0,by omega,hp,by intro t ht; omega⟩
    | succ n ih =>
      intro hex
      by_cases hold : ∃ t,t≤n ∧ ¬P t
      · obtain ⟨T,hT,hp,hbefore⟩:=ih hold
        exact ⟨T,by omega,hp,hbefore⟩
      · have hbefore : ∀ t,t≤n→P t := by
          intro t ht
          apply Classical.byContradiction
          intro hp
          exact hold ⟨t,ht,hp⟩
        obtain ⟨t,ht,hp⟩:=hex
        have he : t=n+1 := by
          apply Classical.byContradiction
          intro hne
          have ht' : t≤n := by omega
          exact hp (hbefore t ht')
        subst t
        exact ⟨n+1,by omega,hp,by intro t ht; exact hbefore t (by omega)⟩
  obtain ⟨n,hn⟩:=hbad
  obtain ⟨T,_,hT,hbefore⟩:=hbounded n ⟨n,by omega,hn⟩
  exact ⟨T,hT,hbefore⟩

/-- Alternating computed clocks force a positive first reserve failure.
Every original state through that time is realized. The terminal stock
is exactly zero or one; no equality with the terminal cap clock is asserted. -/
theorem alternating_first_reserve_failure
    (B : Nat→List Nat) (c : Nat→Nat) (m0 : Nat)
    (hphase0 : c 0=6 ∨ c 0=12)
    (hstep : ∀ t,Charge.step (c t) (B t)=(c (t+1),B (t+1)))
    (hm0 : 2≤m0)
    (hAd0 : Admissible (2*(B 0).length+m0)
      (mirrorRow (B 0) (c 0) m0))
    (halt : ∀ t,capClock (c t) (B t)+
      capClock (c (t+1)) (B (t+1))=1) :
    let g:=fun i=>capClock (c i) (B i)
    let W0:=2*(B 0).length+m0
    let q0:=mirrorRow (B 0) (c 0) m0
    ∃ T,0<T ∧ m0<reserveDemand B g T ∧
      (∀ t,t<T→reserveDemand B g t≤m0) ∧
      (∀ t,t≤T→
        let S:=iterPairs q0 W0 t
        let W:=W0+growthPrefix g t
        let m:=W-2*(B t).length
        S.1=W ∧ (c t=6 ∨ c t=12) ∧
        2*(B t).length+m=W ∧ Admissible W S.2 ∧
        (∀ i,i<W→S.2 i=mirrorRow (B t) (c t) m i) ∧
        (t<T→2≤m ∧ carry S.2 W=g t)) ∧
      ((W0+growthPrefix g T)-2*(B T).length=0 ∨
       (W0+growthPrefix g T)-2*(B T).length=1) := by
  classical
  let g:=fun i=>capClock (c i) (B i)
  let W0:=2*(B 0).length+m0
  let q0:=mirrorRow (B 0) (c 0) m0
  have hnot:=alternating_original_one_stock_no_finite_reserve
    B c m0 hphase0 hstep hAd0 halt
  have hex : ∃ t,¬reserveDemand B g t≤m0 := by
    apply Classical.byContradiction
    intro hn
    apply hnot
    intro t
    apply Classical.byContradiction
    intro ht
    exact hn ⟨t,ht⟩
  obtain ⟨T,hbad,hbefore⟩:=first_bad_prefix
    (fun t=>reserveDemand B g t≤m0) hex
  have hzero : reserveDemand B g 0≤m0 := by
    dsimp only [reserveDemand,growthPrefix]
    omega
  have hT : 0<T := by
    have hne : T≠0 := by
      intro he
      subst T
      exact hbad hzero
    omega
  have hfail : m0<reserveDemand B g T := by omega
  have hreal:=finite_original_single_stock_realization
    B c m0 T hphase0 hstep hm0 hAd0 hbefore
  refine ⟨T,hT,hfail,hbefore,hreal,?_⟩
  have hbound : W0+growthPrefix g T<2*(B T).length+2 := by
    have hf:=hfail
    dsimp only [reserveDemand] at hf
    dsimp only [W0]
    omega
  omega

#print axioms finite_original_single_stock_realization
#print axioms alternating_first_reserve_failure
end NeutralNineCap.FiniteOneStockRealization
