import P196.NeutralNineCap.CanonicalCapPairGrowth
import P196.NeutralNineCap.ActualGrowingCapTerminal
import P196.NeutralNineCap.OneStockPairDeficit
import Lean.PrivateName

/-! No finite protected one-stock reserve under alternating computed cap
clocks. The SAME original row history is obtained from the initial mirror
admissibility and the assumed reserve. Future physicality and terminal
guards are derived, not additional hypotheses. No conclusion is made
about the actual orbit after it loses its two reset cells. -/
namespace NeutralNineCap.AlternatingOneStockReserve
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Agent3
open NeutralNineCap.ActualLocalResetCap
open NeutralNineCap.UnboundedTrimActualRows
open NeutralNineCap.OneStockReserve
open NeutralNineCap.ActualGrowingCapTerminal
open NeutralNineCap.CanonicalCapPairGrowth
open NeutralNineCap.OneStockPairDeficit
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

macro "originalProtectedMirrorLeft" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.mirror_left))
macro "originalProtectedSliceEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.UnboundedTrimActualRows
    `NeutralNineCap.UnboundedTrimActualRows.slice_eq_of_getD))

private theorem snoc_last_getD (xs : List Nat) (b : Nat) :
    (xs ++ [b]).getD ((xs ++ [b]).length-1) 0=b := by
  have hi : (xs ++ [b]).length-1=xs.length := by simp
  rw [hi,originalCapAppendRight xs [b] xs.length (Nat.le_refl _)]
  simp

/-- A prescribed original Charge.step orbit with alternating computed
normalizer carries cannot have a finite all-time two-reset-cell reserve
whose initial mirror row is admissible. Initial head/width/symmetry remain
inside hAd0. Neither actual196 entry nor post-exhaustion behavior is claimed. -/
theorem alternating_original_one_stock_no_finite_reserve
    (B : Nat→List Nat) (c : Nat→Nat) (m0 : Nat)
    (hphase0 : c 0=6 ∨ c 0=12)
    (hstep : ∀ t,Charge.step (c t) (B t)=(c (t+1),B (t+1)))
    (hAd0 : Admissible (2*(B 0).length+m0)
      (mirrorRow (B 0) (c 0) m0))
    (halt : ∀ t,capClock (c t) (B t)+
      capClock (c (t+1)) (B (t+1))=1) :
    ¬∀ t,reserveDemand B (fun i=>capClock (c i) (B i)) t≤m0 := by
  intro hreserve
  let g:=fun i=>capClock (c i) (B i)
  let W0:=2*(B 0).length+m0
  let q0:=mirrorRow (B 0) (c 0) m0
  let W:=fun t=>W0+growthPrefix g t
  let Q:=fun t=>(iterPairs q0 W0 t).2
  let m:=fun t=>W t-2*(B t).length
  change ∀ t,reserveDemand B g t≤m0 at hreserve
  change ∀ t,g t+g (t+1)=1 at halt
  have hreal : ∀ t,(iterPairs q0 W0 t).1=W t ∧
      (c t=6 ∨ c t=12) ∧ 2≤m t ∧ Admissible (W t) (Q t) ∧
      (∀ i,i<W t→Q t i=mirrorRow (B t) (c t) (m t) i) ∧
      carry (Q t) (W t)=g t :=
    original_single_stock_realization B c m0 hphase0 hstep hAd0 hreserve
  have hbudget (t : Nat) : 2*(B t).length+2≤W t := by
    have h:=(reserve_iff_length_growth B g m0).mp hreserve t
    dsimp only [W,W0]
    omega
  have hprefix (t : Nat) : rowSlice (Q t) 0 (B t).length=B t := by
    apply originalProtectedSliceEq
    intro i hi
    have hb:=hbudget t
    have he:=(hreal t).2.2.2.2.1 i (by omega)
    simpa only [Nat.zero_add] using
      he.trans (originalProtectedMirrorLeft (B t) (c t) (m t) i hi)
  have hbounded (t : Nat) : ∀ x ∈ B t,x≤18 := by
    intro x hx
    obtain ⟨i,hi,hx⟩:=List.mem_iff_getElem.mp hx
    have hb:=hbudget t
    have hAd : Admissible (W t) (Q t):=(hreal t).2.2.2.1
    have he:=(hreal t).2.2.2.2.1 i (by omega)
    have hv:=hAd.2.2.1 i (by omega)
    rw [he,originalProtectedMirrorLeft (B t) (c t) (m t) i hi] at hv
    have hv' : (B t)[i]'hi≤18 := by
      simpa only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi] using hv
    rw [hx] at hv'
    exact hv'

  have hgrown (t : Nat) (hg : g t=1) :
      Charge.trim (c (t+1)) (B (t+1))=B (t+1) ∧
      ∃ xs : List Nat, ∃ b : Nat, B (t+1)=xs ++ [b] ∧
        ((c (t+1)=6 ∧ 2≤b) ∨ (c (t+1)=12 ∧ b≤16)) := by
    have hb:=hbudget t
    have hm : 2≤m t:=(hreal t).2.2.1
    have hAd : Admissible (W t) (Q t):=(hreal t).2.2.2.1
    have hc : c t=6 ∨ c t=12:=(hreal t).2.1
    have hk : (B t).length+1<W t := by omega
    have hfirst : Q t (B t).length=c t :=
      ((hreal t).2.2.2.2.1 (B t).length (by omega)).trans
        (originalStockMirrorMiddle (B t) (c t) (m t) (B t).length
          (by omega) (by omega))
    have hsecond : Q t ((B t).length+1)=c t :=
      ((hreal t).2.2.2.2.1 ((B t).length+1) hk).trans
        (originalStockMirrorMiddle (B t) (c t) (m t) ((B t).length+1)
          (by omega) (by omega))
    have hclock : carry (Q t) (W t)=1 :=
      ((hreal t).2.2.2.2.2).trans hg
    have hcap:=actual_growing_cap_terminal_bounds (W t) (Q t) hAd
      (B t).length (c t) hk hc hfirst hsecond hclock
    simp only [hprefix t,hstep t] at hcap
    obtain ⟨_,_,hpos,_,hcanonical,_,_,hcases⟩:=hcap
    have hpos' : 0<(B (t+1)).length:=hpos
    have hne : B (t+1)≠[] := by
      intro he
      rw [he] at hpos'
      simp at hpos'
    obtain ⟨xs,b,hB⟩:=Agent19.TwoStep.exists_snoc (B (t+1)) hne
    have hlast : (B (t+1)).getD ((B (t+1)).length-1) 0=b := by
      simpa only [hB] using snoc_last_getD xs b
    refine ⟨hcanonical,xs,b,hB,?_⟩
    rcases hcases with ⟨_,hnew,hlo,_⟩ | ⟨_,hnew,_,hhi⟩
    · exact Or.inl ⟨hnew,by rw [hlast] at hlo; exact hlo⟩
    · exact Or.inr ⟨hnew,by rw [hlast] at hhi; exact hhi⟩

  have hpairLength (t : Nat) (ht : 0<t)
      (hprev : g (t-1)=1) (hflat : g t=0) (hgrow : g (t+1)=1) :
      (B t).length+1≤(B (t+2)).length := by
    obtain ⟨hcanonical,xs,b,hB,hcases⟩:=hgrown (t-1) hprev
    have hi : t-1+1=t := by omega
    simp only [hi] at hcanonical hB hcases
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
        simpa [g,capClock,hc6] using hflat
      have hg : (Charge.normalize (Charge.step 6 (B t)).2.reverse 1).2=1 := by
        rw [hs1]
        simpa [g,capClock,hcNext] using hgrow
      have hcan : Charge.trim 6 (B t)=B t := by
        simpa only [hc6] using hcanonical
      have hp:=canonical_six_flat_growing_pair_length (B t) (hbounded t)
        hcan ⟨xs,b,hB,hb2⟩ hf hg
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
        simpa [g,capClock,hc12] using hflat
      have hg : (Charge.normalize (Charge.step 12 (B t)).2.reverse 0).2=1 := by
        rw [hs1]
        simpa [g,capClock,hcNext] using hgrow
      have hcan : Charge.trim 12 (B t)=B t := by
        simpa only [hc12] using hcanonical
      have hp:=canonical_twelve_flat_growing_pair_length (B t) (hbounded t)
        hcan ⟨xs,b,hB,hb16⟩ hf hg
      rw [hs1,hs2] at hp
      exact hp

  have htwo (t : Nat) : g (t+2)=g t := by
    have h0:=halt t
    have h1:=halt (t+1)
    rw [show t+1+1=t+2 by omega] at h1
    omega
  have hsame (s n : Nat) : g (s+2*n)=g s := by
    induction n with
    | zero => simp only [Nat.mul_zero,Nat.add_zero]
    | succ n ih =>
      rw [show s+2*(n+1)=(s+2*n)+2 by omega,htwo]
      exact ih
  have hstart : ∃ s : Nat,0<s ∧ g (s-1)=1 ∧ g s=0 := by
    by_cases h0 : g 0=1
    · have h1 : g 1=0 := by have h:=halt 0; omega
      exact ⟨1,by omega,by simpa using h0,h1⟩
    · have h00 : g 0=0 := by have h:=halt 0; omega
      have h1 : g 1=1 := by have h:=halt 0; omega
      have h2 : g 2=0 := by have h:=halt 1; omega
      exact ⟨2,by omega,by simpa using h1,h2⟩
  obtain ⟨s,hs,hprev,hflat⟩:=hstart
  have hclockPairs : ∀ n,
      capClock (c (s+2*n)) (B (s+2*n))+
        capClock (c (s+2*n+1)) (B (s+2*n+1))=1 := by
    intro n
    exact halt (s+2*n)
  have hcapPairs : ∀ n,
      (B (s+2*n)).length+1≤(B (s+2*(n+1))).length := by
    intro n
    have hprev' : g (s+2*n-1)=1 := by
      simpa only [show s+2*n-1=(s-1)+2*n by omega] using
        (hsame (s-1) n).trans hprev
    have hflat' : g (s+2*n)=0 := (hsame s n).trans hflat
    have hgrow' : g (s+2*n+1)=1 := by
      have h:=halt (s+2*n)
      omega
    have h:=hpairLength (s+2*n) (by omega) hprev' hflat' hgrow'
    simpa only [show s+2*n+2=s+2*(n+1) by omega] using h
  exact (pair_growth_no_finite_reserve B c s hclockPairs hcapPairs)
    ⟨m0,hreserve⟩

#print axioms alternating_original_one_stock_no_finite_reserve
end NeutralNineCap.AlternatingOneStockReserve
