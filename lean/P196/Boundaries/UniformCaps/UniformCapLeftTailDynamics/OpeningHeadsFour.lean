import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.OpeningHeadsTransfer

namespace UniformCapOpeningHeads
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N228ReturningRootPairs N76LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Four actual opening edges with any binary synthetic high inlets restrict
the source head. No restriction on the uninspected tail or cap width is used. -/
theorem four_opening_head (W : Nat → List Nat) (c d v : Nat → Nat)
    (hc : ∀ t, t<4 → c t≤1) (a : Nat) (T : List Nat)
    (hroot : W 0=a::T)
    (hE : ∀ t, t<4 →
      Accept (leftFrame (tableFrame t) (c t) (d t) (v t)) (W t) (W (t+1))) :
    a=8 ∨ a=17 ∨ a=18 := by
  apply Classical.byContradiction
  intro hn
  have ha : a≤18 := (hE 0 (by decide)).1 a (by rw [hroot]; simp)
  have ha8 : a≠8 := fun he => hn (Or.inl he)
  have ha17 : a≠17 := fun he => hn (Or.inr (Or.inl he))
  have ha18 : a≠18 := fun he => hn (Or.inr (Or.inr he))
  have hm := OpeningHeads.bad_head_checked ⟨a,by omega⟩ ha8 ha17 ha18
  have h0 : HasPrefix OpeningHeads.bad0 (W 0) := ⟨[a],hm,T,hroot⟩
  have h1 := transfer_uniform_left f0 (c 0) (d 0) (v 0)
    OpeningHeads.bad0 OpeningHeads.bad1 (W 0) (W 1)
    (by decide) (hc 0 (by decide)) (by decide) OpeningHeads.check0 h0
    (by simpa only [frame0_eq] using hE 0 (by decide))
  have h2 := transfer_uniform_left f1 (c 1) (d 1) (v 1)
    OpeningHeads.bad1 OpeningHeads.bad2 (W 1) (W 2)
    (by decide) (hc 1 (by decide)) (by decide) OpeningHeads.check1 h1
    (by simpa only [frame1_eq] using hE 1 (by decide))
  have h3 := transfer_uniform_left f2 (c 2) (d 2) (v 2)
    OpeningHeads.bad2 OpeningHeads.bad3 (W 2) (W 3)
    (by decide) (hc 2 (by decide)) (by decide) OpeningHeads.check2 h2
    (by simpa only [frame2_eq] using hE 2 (by decide))
  have h4 := transfer_uniform_left f3 (c 3) (d 3) (v 3)
    OpeningHeads.bad3 OpeningHeads.bad4 (W 3) (W 4)
    (by decide) (hc 3 (by decide)) (by decide) OpeningHeads.check3 h3
    (by simpa only [frame3_eq] using hE 3 (by decide))
  obtain ⟨S,hS,_,_⟩ := h4
  exact List.not_mem_nil hS

#print axioms four_opening_head
end UniformCapOpeningHeads
