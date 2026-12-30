import P196.NeutralNineCap.FiniteOneStockRealization
import P196.NeutralNineCap.FirstFlatStockExhaustion
import Lean.PrivateName

/-! No complete original one-stock shadow of an alternating cap orbit.
The proposed shadow explicitly allows stock zero or one, but requires
the SAME original iterPairs widths, cap fit, and in-width mirrored rows.
It is a certificate being refuted, not an invariant of the seed196 orbit.
All carries after exhaustion are derived from consecutive actual widths. -/
namespace NeutralNineCap.AlternatingOneStockShadow
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Agent3
open NeutralNineCap.ActualLocalResetCap
open NeutralNineCap.UnboundedTrimActualRows
open NeutralNineCap.OneStockReserve
open NeutralNineCap.FiniteOneStockRealization
open NeutralNineCap.ActualGrowingCapTerminal
open NeutralNineCap.CanonicalCapPairGrowth
open NeutralNineCap.GrowingBulkSuffixTerminal
open NeutralNineCap.FirstFlatStockExhaustion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "originalShadowTrimSuffix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.trim_suffix))
macro "originalShadowTrimIdempotent" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.ActualGrowingCapTerminal
    `NeutralNineCap.ActualGrowingCapTerminal.trim_idempotent))
macro "originalShadowSnocLast" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.AlternatingOneStockReserve
    `NeutralNineCap.AlternatingOneStockReserve.snoc_last_getD))

/-- The complete proposed shadow; no resetting-cell lower bound occurs. -/
def FullOneStockShadow (B : Nat→List Nat) (c : Nat→Nat) (m0 : Nat) : Prop :=
  let g:=fun i=>capClock (c i) (B i)
  let W0:=2*(B 0).length+m0
  let q0:=mirrorRow (B 0) (c 0) m0
  ∀ t,
    let W:=W0+growthPrefix g t
    (iterPairs q0 W0 t).1=W ∧ 2*(B t).length≤W ∧
    (∀ i,i<W→(iterPairs q0 W0 t).2 i=
      mirrorRow (B t) (c t) (W-2*(B t).length) i)

private def LastGuard (c : Nat) (B : List Nat) : Prop :=
  ∃ xs : List Nat, ∃ b : Nat, B=xs++[b] ∧
    ((c=6 ∧ 2≤b) ∨ (c=12 ∧ b≤16))

private theorem guard_of_last
    (c : Nat) (B : List Nat) (hpos : 0<B.length)
    (h : (c=6 ∧ 2≤B.getD (B.length-1) 0) ∨
         (c=12 ∧ B.getD (B.length-1) 0≤16)) :
    LastGuard c B := by
  have hne : B≠[] := by intro he; rw [he] at hpos; simp at hpos
  obtain ⟨xs,b,hB⟩:=Agent19.TwoStep.exists_snoc B hne
  have hlast : B.getD (B.length-1) 0=b := by
    simpa only [hB] using originalShadowSnocLast xs b
  exact ⟨xs,b,hB,by simpa only [hlast] using h⟩

/-- Only original normalizer length and the existing trim decomposition
are used. This bound remains valid with no protected stock cells. -/
private theorem step_cap_length (c : Nat) (B : List Nat) :
    (Charge.step c B).2.length≤B.length+1 := by
  let k:=if c<9 then 0 else 1
  let d:=c-9*k
  let left:=Charge.normalize B 0
  let right:=Charge.normalize B.reverse k
  let u:=c+left.2-10*k
  let R:=if right.2=1 then 1::right.1.reverse else right.1.reverse++[d]
  let raw:=List.zipWith Nat.add (left.1++[u]) R
  have hl : left.1.length=B.length:=Charge.normalize_length B 0
  have hr : right.1.length=B.length := by
    simpa only [List.length_reverse] using Charge.normalize_length B.reverse k
  have hR : R.length=B.length+1 := by
    dsimp only [R]
    split <;> simp [hl,hr]
  have hraw : raw.length=B.length+1 := by
    simp [raw,hl,hR]
  obtain ⟨a,ha⟩:=originalShadowTrimSuffix (2*d) raw
  have hlen:=congrArg List.length ha
  simp only [List.length_append,List.length_replicate,hraw] at hlen
  change (Charge.trim (2*d) raw).length≤B.length+1
  omega

private theorem step_cap_canonical (c : Nat) (B : List Nat) :
    Charge.trim (Charge.step c B).1 (Charge.step c B).2=
      (Charge.step c B).2 := by
  unfold Charge.step
  dsimp only
  exact originalShadowTrimIdempotent _ _

private theorem guarded_pair_length
    (B : Nat→List Nat) (c : Nat→Nat)
    (hstep : ∀ t,Charge.step (c t) (B t)=(c (t+1),B (t+1)))
    (t : Nat) (hB : ∀ x∈B t,x≤18)
    (hcanonical : Charge.trim (c t) (B t)=B t)
    (hguard : LastGuard (c t) (B t))
    (hflat : capClock (c t) (B t)=0)
    (hgrow : capClock (c (t+1)) (B (t+1))=1) :
    (B t).length+1≤(B (t+2)).length := by
  obtain ⟨xs,b,hBsnoc,hcases⟩:=hguard
  rcases hcases with ⟨hc6,hb2⟩ | ⟨hc12,hb16⟩
  · have hs1 : Charge.step 6 (B t)=(c (t+1),B (t+1)) := by
      simpa only [hc6] using hstep t
    have hcNext : c (t+1)=12 := by
      have h:=congrArg Prod.fst hs1
      change 12=c (t+1) at h
      exact h.symm
    have hs2 : Charge.step 12 (B (t+1))=(c (t+2),B (t+2)) := by
      simpa only [hcNext,show t+1+1=t+2 by omega] using hstep (t+1)
    have hf : (Charge.normalize (B t).reverse 0).2=0 := by
      simpa [capClock,hc6] using hflat
    have hg : (Charge.normalize (Charge.step 6 (B t)).2.reverse 1).2=1 := by
      rw [hs1]
      simpa [capClock,hcNext] using hgrow
    have hcan : Charge.trim 6 (B t)=B t := by
      simpa only [hc6] using hcanonical
    have hp:=canonical_six_flat_growing_pair_length (B t) hB
      hcan ⟨xs,b,hBsnoc,hb2⟩ hf hg
    rw [hs1,hs2] at hp
    exact hp
  · have hs1 : Charge.step 12 (B t)=(c (t+1),B (t+1)) := by
      simpa only [hc12] using hstep t
    have hcNext : c (t+1)=6 := by
      have h:=congrArg Prod.fst hs1
      change 6=c (t+1) at h
      exact h.symm
    have hs2 : Charge.step 6 (B (t+1))=(c (t+2),B (t+2)) := by
      simpa only [hcNext,show t+1+1=t+2 by omega] using hstep (t+1)
    have hf : (Charge.normalize (B t).reverse 1).2=0 := by
      simpa [capClock,hc12] using hflat
    have hg : (Charge.normalize (Charge.step 12 (B t)).2.reverse 0).2=1 := by
      rw [hs1]
      simpa [capClock,hcNext] using hgrow
    have hcan : Charge.trim 12 (B t)=B t := by
      simpa only [hc12] using hcanonical
    have hp:=canonical_twelve_flat_growing_pair_length (B t) hB
      hcan ⟨xs,b,hBsnoc,hb16⟩ hf hg
    rw [hs1,hs2] at hp
    exact hp

/-- No all-time certificate of matching original widths and complete
mirrored rows exists, even if its computed stock is allowed zero or one.
The initial row is supplied as admissible; no actual196 entry is asserted. -/
theorem alternating_original_one_stock_no_full_shadow
    (B : Nat→List Nat) (c : Nat→Nat) (m0 : Nat)
    (hphase0 : c 0=6 ∨ c 0=12)
    (hstep : ∀ t,Charge.step (c t) (B t)=(c (t+1),B (t+1)))
    (hm0 : 2≤m0)
    (hAd0 : Admissible (2*(B 0).length+m0)
      (mirrorRow (B 0) (c 0) m0))
    (halt : ∀ t,capClock (c t) (B t)+
      capClock (c (t+1)) (B (t+1))=1) :
    ¬FullOneStockShadow B c m0 := by
  intro hshadow
  let g:=fun i=>capClock (c i) (B i)
  let W0:=2*(B 0).length+m0
  let q0:=mirrorRow (B 0) (c 0) m0
  let W:=fun t=>W0+growthPrefix g t
  let Q:=fun t=>(iterPairs q0 W0 t).2
  let m:=fun t=>W t-2*(B t).length
  change ∀ t,(iterPairs q0 W0 t).1=W t ∧ 2*(B t).length≤W t ∧
    (∀ i,i<W t→Q t i=mirrorRow (B t) (c t) (m t) i) at hshadow
  change ∀ t,g t+g (t+1)=1 at halt
  have hwidth (t : Nat) : (iterPairs q0 W0 t).1=W t:=(hshadow t).1
  have hfit (t : Nat) : 2*(B t).length≤W t:=(hshadow t).2.1
  have heq (t : Nat) : ∀ i,i<W t→Q t i=mirrorRow (B t) (c t) (m t) i:=
    (hshadow t).2.2
  have htotal (t : Nat) : 2*(B t).length+m t=W t := by
    have h:=hfit t
    dsimp only [m]
    omega
  have hAd (t : Nat) : Admissible (W t) (Q t) := by
    simpa only [hwidth t] using CarryHistory.iterPairs_admissible q0 W0 t hAd0
  have hWnext (t : Nat) : W (t+1)=W t+g t := by
    dsimp only [W]
    rw [growthPrefix]
    omega
  have hQnext (t : Nat) : Q (t+1)=nextColumns (Q t) (W t) := by
    change nextColumns (Q t) (iterPairs q0 W0 t).1=nextColumns (Q t) (W t)
    rw [hwidth t]
  have hnextWidth (t : Nat) : nextWidth (Q t) (W t)=W (t+1) := by
    have h:=hwidth (t+1)
    change nextWidth (Q t) (iterPairs q0 W0 t).1=W (t+1) at h
    simpa only [hwidth t] using h
  have hactual (t : Nat) : carry (Q t) (W t)=g t := by
    have hb:=carry_bounded (Q t) (W t) (hAd t).2.2.1 (W t) (Nat.le_refl _)
    have hw:=hnextWidth t
    have hn:=hWnext t
    by_cases hz : carry (Q t) (W t)=0
    · simp only [nextWidth,hz,ite_true] at hw
      omega
    · simp only [nextWidth,hz,ite_false] at hw
      omega
  have hphase (t : Nat) : c t=6 ∨ c t=12 := by
    induction t with
    | zero => exact hphase0
    | succ t ih =>
      have h:=congrArg Prod.fst (hstep t)
      rcases ih with hc|hc
      · rw [hc] at h
        change 12=c (t+1) at h
        exact Or.inr h.symm
      · rw [hc] at h
        change 6=c (t+1) at h
        exact Or.inl h.symm
  have hcanonical (t : Nat) (ht : 0<t) :
      Charge.trim (c t) (B t)=B t := by
    cases t with
    | zero => omega
    | succ t => simpa only [hstep t] using step_cap_canonical (c t) (B t)
  have hlength (t : Nat) : (B (t+1)).length≤(B t).length+1 := by
    simpa only [hstep t] using step_cap_length (c t) (B t)
  have hleft (t i : Nat) (hi : i<(B t).length) :
      Q t i=(B t).getD i 0 := by
    have hf:=hfit t
    exact (heq t i (by omega)).trans
      (originalProtectedMirrorLeft (B t) (c t) (m t) i hi)
  have hprefix (t : Nat) : rowSlice (Q t) 0 (B t).length=B t := by
    apply originalProtectedSliceEq
    intro i hi
    simpa only [Nat.zero_add] using hleft t i hi
  have hbounded (t : Nat) : ∀ x∈B t,x≤18 := by
    intro x hx
    obtain ⟨i,hi,hx⟩:=List.mem_iff_getElem.mp hx
    have hf:=hfit t
    have hv:=(hAd t).2.2.1 i (by omega)
    rw [hleft t i hi] at hv
    have hv' : (B t)[i]'hi≤18 := by
      simpa only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi] using hv
    rw [hx] at hv'
    exact hv'
  have hWpair (t : Nat) : W (t+2)=W t+1 := by
    have h1:=hWnext t
    have h2:=hWnext (t+1)
    have h:=halt t
    rw [show t+1+1=t+2 by omega] at h2
    omega
  have htwo (t : Nat) : g (t+2)=g t := by
    have h1:=halt t
    have h2:=halt (t+1)
    rw [show t+1+1=t+2 by omega] at h2
    omega
  have hzeroImpossible (t : Nat) (ht : 0<t) (hz : m t=0)
      (hf : g t=0) (hg : LastGuard (c t) (B t)) : False := by
    have hn : g (t+1)=1 := by have h:=halt t; omega
    have hp:=guarded_pair_length B c hstep t (hbounded t)
      (hcanonical t ht) hg hf hn
    have hw:=hWpair t
    have h0:=htotal t
    have h2:=hfit (t+2)
    omega

  have hprotectedGuard (t : Nat) (hm : 2≤m t) (hg : g t=1) :
      LastGuard (c (t+1)) (B (t+1)) := by
    have ht:=htotal t
    have hk : (B t).length+1<W t := by omega
    have hfirst : Q t (B t).length=c t :=
      (heq t (B t).length (by omega)).trans
        (originalStockMirrorMiddle (B t) (c t) (m t) (B t).length
          (Nat.le_refl _) (by omega))
    have hsecond : Q t ((B t).length+1)=c t :=
      (heq t ((B t).length+1) hk).trans
        (originalStockMirrorMiddle (B t) (c t) (m t) ((B t).length+1)
          (by omega) (by omega))
    have hh:=actual_growing_cap_terminal_bounds (W t) (Q t) (hAd t)
      (B t).length (c t) hk (hphase t) hfirst hsecond ((hactual t).trans hg)
    simp only [hprefix t,hstep t] at hh
    obtain ⟨_,_,hpos,_,_,_,_,hcases⟩:=hh
    apply guard_of_last (c (t+1)) (B (t+1)) hpos
    rcases hcases with ⟨_,hc,hlo,_⟩ | ⟨_,hc,_,hhi⟩
    · exact Or.inl ⟨hc,hlo⟩
    · exact Or.inr ⟨hc,hhi⟩

  have hsingleGuard (t : Nat) (hm : m t=1) (hg : g t=1)
      (hz : m (t+1)=0) :
      LastGuard (c (t+1)) (B (t+1)) := by
    have ht:=htotal t
    have hn:=htotal (t+1)
    have hw:=hWnext t
    have hlen : (B (t+1)).length=(B t).length+1 := by omega
    have hk : (B t).length<W t := by omega
    have hcell : Q t (B t).length=c t :=
      (heq t (B t).length hk).trans
        (originalStockMirrorMiddle (B t) (c t) (m t) (B t).length
          (Nat.le_refl _) (by omega))
    have hlast : (B (t+1)).getD ((B (t+1)).length-1) 0=
        nextColumns (Q t) (W t) (B t).length := by
      have he:=(hleft (t+1) (B t).length (by omega)).symm
      rw [hQnext t] at he
      simpa only [show (B (t+1)).length-1=(B t).length by omega] using he
    apply guard_of_last (c (t+1)) (B (t+1)) (by omega)
    rcases hphase t with hc6|hc12
    · have hb:=growing_bulk_suffix_terminal_bounds (W t) (Q t) (hAd t)
        ((hactual t).trans hg) 6 6 (Or.inr ⟨rfl,rfl⟩)
        (B t).length (B t).length (Nat.le_refl _) hk
        (hcell.trans hc6) (by intro i hi hi'; omega)
      have hcNext : c (t+1)=12 := by
        have he:=congrArg Prod.fst (hstep t)
        rw [hc6] at he
        change 12=c (t+1) at he
        exact he.symm
      exact Or.inr ⟨hcNext,by rw [hlast]; exact hb.2⟩
    · have hb:=growing_bulk_suffix_terminal_bounds (W t) (Q t) (hAd t)
        ((hactual t).trans hg) 12 3 (Or.inl ⟨rfl,rfl⟩)
        (B t).length (B t).length (Nat.le_refl _) hk
        (hcell.trans hc12) (by intro i hi hi'; omega)
      have hcNext : c (t+1)=6 := by
        have he:=congrArg Prod.fst (hstep t)
        rw [hc12] at he
        change 6=c (t+1) at he
        exact he.symm
      exact Or.inl ⟨hcNext,by rw [hlast]; exact hb.1⟩

  have hflatCenters (t : Nat) (hm : 2≤m t) (hf : g t=0)
      (hloss : m (t+1)<2) :
      (m t=2 ∧ (Q (t+2) ((B t).length+1)=8 ∨
                 Q (t+2) ((B t).length+1)=10)) ∨
      (m t=3 ∧ (Q (t+2) ((B t).length+1)=7 ∨
                 Q (t+2) ((B t).length+1)=11)) := by
    let R:=mirrorRow (B t) (c t) (m t)
    have ht:=htotal t
    have hAR : Admissible (2*(B t).length+m t) R := by
      simpa only [ht] using
        NormalizationBridge.admissible_congr (W t) (Q t) R (hAd t) (heq t)
    have hW1 : W (t+1)=W t := by
      have h:=hWnext t
      omega
    have hW2 : W (t+2)=W t+1:=hWpair t
    have hg1 : g (t+1)=1 := by have h:=halt t; omega
    have hr0 : carry R (W t)=0 :=
      (carry_congr_upto (Q t) R (W t) (heq t) (W t)
        (Nat.le_refl _)).symm.trans ((hactual t).trans hf)
    have hrflat : carry R (2*(B t).length+m t)=0 := by
      simpa only [ht] using hr0
    have hlose : 2*(B t).length+m t-
        2*(Charge.step (c t) (B t)).2.length<2 := by
      change W (t+1)-2*(B (t+1)).length<2 at hloss
      rw [hW1] at hloss
      simpa only [ht,hstep t] using hloss
    have hgc :
        (Charge.normalize (Charge.step (c t) (B t)).2.reverse
          (if (Charge.step (c t) (B t)).1<9 then 0 else 1)).2=1 := by
      rw [hstep t]
      exact hg1
    have hc:=first_flat_stock_exhaustion_then_growth (B t) (c t) (m t)
      (hphase t) hm hAR hrflat hlose hgc
    simp only [ht] at hc
    obtain ⟨_,_,hcenters⟩:=hc
    have he1 : ∀ i,i<W t→Q (t+1) i=nextColumns R (W t) i := by
      intro i hi
      rw [hQnext t]
      exact originalFiniteStockSameColumns (W t) (Q t) R (hAd t).1
        (heq t) i (by rw [hnextWidth t,hW1]; exact hi)
    have hA1 : Admissible (W t) (Q (t+1)) := by
      simpa only [hW1] using hAd (t+1)
    have hNW1 : nextWidth (Q (t+1)) (W t)=W t+1 := by
      simpa only [hW1,show t+1+1=t+2 by omega,hW2] using hnextWidth (t+1)
    have he2 : ∀ i,i<W t+1→
        Q (t+2) i=nextColumns (nextColumns R (W t)) (W t) i := by
      intro i hi
      rw [show t+2=(t+1)+1 by omega,hQnext (t+1),hW1]
      exact originalFiniteStockSameColumns (W t) (Q (t+1))
        (nextColumns R (W t)) hA1.1 he1 i (by rw [hNW1]; exact hi)
    have hi : (B t).length+1<W t+1 := by omega
    rcases hcenters with ⟨hm2,hcases⟩ | ⟨hm3,hcases⟩
    · refine Or.inl ⟨hm2,?_⟩
      rcases hcases with ⟨_,h8⟩ | ⟨_,h10⟩
      · exact Or.inl ((he2 _ hi).trans h8)
      · exact Or.inr ((he2 _ hi).trans h10)
    · refine Or.inr ⟨hm3,?_⟩
      rcases hcases with ⟨_,h7,_⟩ | ⟨_,h11,_⟩
      · exact Or.inl ((he2 _ hi).trans h7)
      · exact Or.inr ((he2 _ hi).trans h11)

  obtain ⟨T,hT,_,hbefore,_,hsmall⟩:=
    alternating_first_reserve_failure B c m0 hphase0 hstep hm0 hAd0 halt
  change ∀ s,s<T→reserveDemand B g s≤m0 at hbefore
  change m T=0 ∨ m T=1 at hsmall
  cases T with
  | zero => omega
  | succ t =>
    have hmPre : 2≤m t := by
      have hb:=hbefore t (by omega)
      have hbudget : 2*(B t).length+2≤W t := by
        dsimp only [reserveDemand] at hb
        dsimp only [W,W0]
        omega
      dsimp only [m]
      omega
    have hmSmall : m (t+1)<2 := by rcases hsmall with h|h <;> omega
    have hbit : g t=0 ∨ g t=1 := by have h:=halt t; omega
    rcases hbit with hf|hg
    · have ht:=htotal t
      have ht2:=htotal (t+2)
      have hw2:=hWpair t
      rcases hflatCenters t hmPre hf hmSmall with
        ⟨hm2,hcenter⟩ | ⟨hm3,hcenter⟩
      · have hi : (B t).length+1<W (t+2) := by omega
        have hlo : (B (t+2)).length≤(B t).length+1 := by omega
        have hhi : (B t).length+1<(B (t+2)).length+m (t+2) := by omega
        have hnom : Q (t+2) ((B t).length+1)=c (t+2) :=
          (heq (t+2) _ hi).trans
            (originalStockMirrorMiddle (B (t+2)) (c (t+2)) (m (t+2))
              ((B t).length+1) hlo hhi)
        rcases hcenter with hc8|hc10 <;>
          rcases hphase (t+2) with hc6|hc12 <;> omega
      · have hz : m (t+2)=0 := by
          by_cases hz : m (t+2)=0
          · exact hz
          · have hi : (B t).length+1<W (t+2) := by omega
            have hlo : (B (t+2)).length≤(B t).length+1 := by omega
            have hhi : (B t).length+1<(B (t+2)).length+m (t+2) := by omega
            have hnom : Q (t+2) ((B t).length+1)=c (t+2) :=
              (heq (t+2) _ hi).trans
                (originalStockMirrorMiddle (B (t+2)) (c (t+2)) (m (t+2))
                  ((B t).length+1) hlo hhi)
            rcases hcenter with hc7|hc11 <;>
              rcases hphase (t+2) with hc6|hc12 <;> omega
        have hlen : (B (t+2)).length=(B t).length+2 := by omega
        have hlast : (B (t+2)).getD ((B (t+2)).length-1) 0=
            Q (t+2) ((B t).length+1) := by
          have h:=(hleft (t+2) ((B t).length+1) (by omega)).symm
          simpa only [show (B (t+2)).length-1=(B t).length+1 by omega] using h
        have hguard : LastGuard (c (t+2)) (B (t+2)) := by
          apply guard_of_last _ _ (by omega)
          have hlo : 2≤(B (t+2)).getD ((B (t+2)).length-1) 0 := by
            rw [hlast]
            rcases hcenter with h|h <;> omega
          have hhi : (B (t+2)).getD ((B (t+2)).length-1) 0≤16 := by
            rw [hlast]
            rcases hcenter with h|h <;> omega
          rcases hphase (t+2) with hc6|hc12
          · exact Or.inl ⟨hc6,hlo⟩
          · exact Or.inr ⟨hc12,hhi⟩
        exact hzeroImpossible (t+2) (by omega) hz ((htwo t).trans hf) hguard
    · let n:=t+1
      have hmOne : m n=1 := by
        have h0:=htotal t
        have h1:=htotal (t+1)
        have hw:=hWnext t
        have hl:=hlength t
        change m (t+1)=1
        omega
      have hn : 0<n := by dsimp only [n]; omega
      have hflat : g n=0 := by
        have h:=halt t
        dsimp only [n]
        omega
      have hgrow : g (n+1)=1 := by have h:=halt n; omega
      have hguard : LastGuard (c n) (B n):=hprotectedGuard t hmPre hg
      have hp:=guarded_pair_length B c hstep n (hbounded n)
        (hcanonical n hn) hguard hflat hgrow
      have hz : m (n+2)=0 := by
        have h0:=htotal n
        have h2:=htotal (n+2)
        have hw:=hWpair n
        omega
      have hmMiddle : m (n+1)=1 := by
        have h0:=htotal n
        have h1:=htotal (n+1)
        have h2:=htotal (n+2)
        have hw1:=hWnext n
        have hw2:=hWnext (n+1)
        have hl:=hlength (n+1)
        rw [show n+1+1=n+2 by omega] at hw2 hl
        omega
      have hnextGuard : LastGuard (c (n+2)) (B (n+2)) := by
        have hz' : m (n+1+1)=0 := by simpa only [show n+1+1=n+2 by omega] using hz
        simpa only [show n+1+1=n+2 by omega] using
          hsingleGuard (n+1) hmMiddle hgrow hz'
      exact hzeroImpossible (n+2) (by omega) hz ((htwo n).trans hflat) hnextGuard

#print axioms alternating_original_one_stock_no_full_shadow
end NeutralNineCap.AlternatingOneStockShadow
