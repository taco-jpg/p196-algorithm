import P196.NeutralNineCap.UnboundedTrimActualRows
import Lean.PrivateName

/-! A finite reserve for a prescribed original cap orbit.
The reserve condition is computed from cap lengths and the SAME cap
normalizer carries. It implies an all-time original finite-row lift.
No concrete all-time cap orbit or entry from 196 is supplied here.
The existing exterior trim ledger is not reproved. -/
namespace NeutralNineCap.OneStockReserve
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Agent3
open NeutralNineCap.ActualLocalResetCap
open NeutralNineCap.UnboundedTrimActualRows
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- Exact reuse of the unchanged original mirror helpers in source981. -/
macro "originalStockMirrorMiddle" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.mirror_middle))

macro "originalStockMirrorPrefix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.mirror_prefix))

def capClock (c : Nat) (B : List Nat) : Nat :=
  (Charge.normalize B.reverse (if c<9 then 0 else 1)).2

def growthPrefix (g : Nat→Nat) : Nat→Nat
  | 0=>0
  | t+1=>growthPrefix g t+g t

/-- Required initial stock for the state at time t to retain two
resetting cells. Natural subtraction truncates irrelevant negative
requirements to zero; the time-zero requirement is exactly two. -/
def reserveDemand (B : Nat→List Nat) (g : Nat→Nat) (t : Nat) : Nat :=
  2*(B t).length+2-(2*(B 0).length+growthPrefix g t)

theorem reserve_iff_length_growth
    (B : Nat→List Nat) (g : Nat→Nat) (m0 : Nat) :
    (∀ t,reserveDemand B g t≤m0) ↔
    (∀ t,2*(B t).length+2≤m0+2*(B 0).length+growthPrefix g t) := by
  constructor
  · intro h t
    have ht:=h t
    dsimp only [reserveDemand] at ht
    omega
  · intro h t
    have ht:=h t
    dsimp only [reserveDemand]
    omega

/-- This is the exact cutoff, not merely a sufficient coarse bound. -/
theorem reserve_iff_stock_at_least_two
    (B : Nat→List Nat) (g : Nat→Nat) (m0 : Nat) :
    (∀ t,reserveDemand B g t≤m0) ↔
    (∀ t,2≤(2*(B 0).length+m0+growthPrefix g t)-2*(B t).length) := by
  rw [reserve_iff_length_growth]
  constructor
  · intro h t
    have ht:=h t
    omega
  · intro h t
    have ht:=h t
    omega

/-- Finite stock exists precisely when twice the cap length minus
cumulative growth is bounded above. Cap lengths need not be bounded. -/
theorem finite_reserve_iff_bounded_deficit
    (B : Nat→List Nat) (g : Nat→Nat) :
    (∃ m0,∀ t,reserveDemand B g t≤m0) ↔
    (∃ K,∀ t,2*(B t).length≤K+growthPrefix g t) := by
  constructor
  · rintro ⟨m0,hm⟩
    refine ⟨m0+2*(B 0).length,?_⟩
    intro t
    have ht:=(reserve_iff_length_growth B g m0).mp hm t
    omega
  · rintro ⟨K,hK⟩
    refine ⟨K+2,?_⟩
    apply (reserve_iff_length_growth B g (K+2)).mpr
    intro t
    have ht:=hK t
    omega

private theorem same_width
    (W : Nat) (q r : Nat→Nat) (he : ∀ i,i<W→q i=r i) :
    nextWidth q W=nextWidth r W := by
  have hc:=carry_congr_upto q r W he W (Nat.le_refl W)
  simp only [nextWidth,hc]

/-- Only in-width equality is transported; flat output outside its
physical width is deliberately not identified. -/
private theorem same_next_columns
    (W : Nat) (q r : Nat→Nat) (hW : 0<W)
    (he : ∀ i,i<W→q i=r i) (i : Nat) (hi : i<nextWidth q W) :
    nextColumns q W i=nextColumns r W i := by
  have hc:=carry_congr_upto q r W he W (Nat.le_refl W)
  by_cases hz : carry q W=0
  · have hrz : carry r W=0:=hc.symm.trans hz
    have hi' : i<W := by
      simpa only [nextWidth,hz,ite_true] using hi
    have hj : W-1-i<W := by omega
    simp only [nextColumns,hz,hrz,ite_true,columnSum,reflected]
    exact congrArg2 Nat.add
      (output_congr_upto q r W he i hi')
      (output_congr_upto q r W he (W-1-i) hj)
  · have hrz : ¬carry r W=0 := by
      intro hr
      exact hz (hc.trans hr)
    simp only [nextColumns,if_neg hz,if_neg hrz,columnSum,reflected]
    exact congrArg2 Nat.add
      (extended_congr_upto q r W he i)
      (extended_congr_upto q r W he (W+1-1-i))

private theorem mirror_actual_clock
    (B : List Nat) (c m : Nat)
    (hAd : Admissible (2*B.length+m) (mirrorRow B c m))
    (hc : c=6 ∨ c=12) (hm : 2≤m) :
    carry (mirrorRow B c m) (2*B.length+m)=capClock c B := by
  have hcell : mirrorRow B c m B.length=c:=
    originalStockMirrorMiddle B c m B.length (by omega) (by omega)
  have h:=actual_local_reset_clock (2*B.length+m) (mirrorRow B c m)
    hAd B.length c (by omega) hc hcell
  rw [originalStockMirrorPrefix B c m] at h
  exact h.symm

/-- A bounded cap deficit supplies one finite initial row whose SAME
original iterPairs orbit realizes the entire prescribed cap orbit.
The supplied orbit is a Charge.step orbit; its growth is its own
normalizer carry. No future physicality, free port, or external clock
premise is added. This is not an entry statement for the seed 196. -/
theorem original_single_stock_realization
    (B : Nat→List Nat) (c : Nat→Nat) (m0 : Nat)
    (hphase0 : c 0=6 ∨ c 0=12)
    (hstep : ∀ t,Charge.step (c t) (B t)=(c (t+1),B (t+1)))
    (hAd0 : Admissible (2*(B 0).length+m0) (mirrorRow (B 0) (c 0) m0))
    (hreserve : ∀ t,reserveDemand B (fun i=>capClock (c i) (B i)) t≤m0) :
    let g:=fun i=>capClock (c i) (B i)
    let W0:=2*(B 0).length+m0
    let q0:=mirrorRow (B 0) (c 0) m0
    ∀ t,
      let S:=iterPairs q0 W0 t
      let W:=W0+growthPrefix g t
      let m:=W-2*(B t).length
      S.1=W ∧ (c t=6 ∨ c t=12) ∧ 2≤m ∧ Admissible W S.2 ∧
      (∀ i,i<W→S.2 i=mirrorRow (B t) (c t) m i) ∧
      carry S.2 W=g t := by
  let g:=fun i=>capClock (c i) (B i)
  let W0:=2*(B 0).length+m0
  let q0:=mirrorRow (B 0) (c 0) m0
  let W:=fun t=>W0+growthPrefix g t
  let m:=fun t=>W t-2*(B t).length
  change ∀ t,(iterPairs q0 W0 t).1=W t ∧
    (c t=6 ∨ c t=12) ∧ 2≤m t ∧
    Admissible (W t) (iterPairs q0 W0 t).2 ∧
    (∀ i,i<W t→(iterPairs q0 W0 t).2 i=mirrorRow (B t) (c t) (m t) i) ∧
    carry (iterPairs q0 W0 t).2 (W t)=g t
  have hbudget (t : Nat) : 2*(B t).length+2≤W t := by
    have ht:=(reserve_iff_length_growth B g m0).mp hreserve t
    dsimp only [W,W0]
    omega
  have hm (t : Nat) : 2≤m t := by
    have ht:=hbudget t
    dsimp only [m]
    omega
  have htotal (t : Nat) : 2*(B t).length+m t=W t := by
    have ht:=hbudget t
    dsimp only [m]
    omega
  have hm0 : m0=m 0 := by
    dsimp only [m,W,W0,growthPrefix]
    omega
  have hstates : ∀ t,(iterPairs q0 W0 t).1=W t ∧
      (c t=6 ∨ c t=12) ∧
      (∀ i,i<W t→(iterPairs q0 W0 t).2 i=mirrorRow (B t) (c t) (m t) i) := by
    intro t
    induction t with
    | zero =>
      refine ⟨rfl,hphase0,?_⟩
      intro i _
      change mirrorRow (B 0) (c 0) m0 i=mirrorRow (B 0) (c 0) (m 0) i
      rw [hm0]
    | succ t ih =>
      obtain ⟨hprevW,hphase,heq⟩:=ih
      let Q:=(iterPairs q0 W0 t).2
      let R:=mirrorRow (B t) (c t) (m t)
      have hAQ : Admissible (W t) Q := by
        simpa only [hprevW] using CarryHistory.iterPairs_admissible q0 W0 t hAd0
      have hAR : Admissible (2*(B t).length+m t) R := by
        simpa only [htotal t] using
          NormalizationBridge.admissible_congr (W t) Q R hAQ heq
      have hcg : carry R (W t)=g t := by
        simpa only [htotal t] using
          mirror_actual_clock (B t) (c t) (m t) hAR hphase (hm t)
      obtain ⟨_,hphase',hw,_,_,_,_,_,he⟩:=
        one_stock_transfer (B t) (c t) (m t) hphase (hm t) hAR
      have hWnext : W (t+1)=W t+g t := by
        dsimp only [W]
        rw [growthPrefix]
        omega
      have hphaseNext : c (t+1)=6 ∨ c (t+1)=12 := by
        simpa only [hstep t] using hphase'
      have hwAtW : nextWidth R (W t)=W t+carry R (W t) := by
        simpa only [htotal t] using hw
      have hwCanonical : nextWidth R (W t)=W (t+1) := by
        rw [hcg,←hWnext] at hwAtW
        exact hwAtW
      have heAtW : ∀ i,i<W t+carry R (W t)→
          nextColumns R (W t) i=mirrorRow (B (t+1)) (c (t+1))
            (W t+carry R (W t)-2*(B (t+1)).length) i := by
        simpa only [hstep t,htotal t] using he
      have heCanonical : ∀ i,i<W (t+1)→
          nextColumns R (W t) i=mirrorRow (B (t+1)) (c (t+1)) (m (t+1)) i := by
        rw [hcg,←hWnext] at heAtW
        exact heAtW
      have hwActual : nextWidth Q (W t)=W (t+1):=
        (same_width (W t) Q R heq).trans hwCanonical
      refine ⟨?_,hphaseNext,?_⟩
      · change nextWidth Q (iterPairs q0 W0 t).1=W (t+1)
        rw [hprevW]
        exact hwActual
      · intro i hi
        change nextColumns Q (iterPairs q0 W0 t).1 i=_
        rw [hprevW]
        exact (same_next_columns (W t) Q R hAQ.1 heq i
          (by rw [hwActual]; exact hi)).trans (heCanonical i hi)
  intro t
  obtain ⟨hwidth,hphase,heq⟩:=hstates t
  let Q:=(iterPairs q0 W0 t).2
  let R:=mirrorRow (B t) (c t) (m t)
  have hAQ : Admissible (W t) Q := by
    simpa only [hwidth] using CarryHistory.iterPairs_admissible q0 W0 t hAd0
  have hAR : Admissible (2*(B t).length+m t) R := by
    simpa only [htotal t] using
      NormalizationBridge.admissible_congr (W t) Q R hAQ heq
  have hcg : carry R (W t)=g t := by
    simpa only [htotal t] using
      mirror_actual_clock (B t) (c t) (m t) hAR hphase (hm t)
  have hactual : carry Q (W t)=g t:=
    (carry_congr_upto Q R (W t) heq (W t) (Nat.le_refl _)).trans hcg
  exact ⟨hwidth,hphase,hm t,hAQ,heq,hactual⟩

#print axioms reserve_iff_length_growth
#print axioms reserve_iff_stock_at_least_two
#print axioms finite_reserve_iff_bounded_deficit
#print axioms original_single_stock_realization
end NeutralNineCap.OneStockReserve
