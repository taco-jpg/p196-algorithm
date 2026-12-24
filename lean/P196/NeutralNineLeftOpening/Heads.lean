import P196.NeutralNineLeftOpening.Transfer
import P196.N228ReturningRootPairs.OpeningHeads

/-! Thin actual-neutral-LEFT consumer of d64b's four checked opening-head
certificates. The existing bad-head tables are imported unchanged. -/
namespace NeutralNineLeftOpening
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem four_head (W : Nat → List Nat) (C : Nat → Nat)
    (a : Nat) (T : List Nat) (hroot : W 0=a::T)
    (hE : ∀ t, t<4 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) :
    a=8 ∨ a=17 ∨ a=18 := by
  apply Classical.byContradiction
  intro hn
  have ha : a≤18 := (hE 0 (by decide)).1 a (by rw [hroot]; simp)
  have ha8 : a≠8 := fun he => hn (Or.inl he)
  have ha17 : a≠17 := fun he => hn (Or.inr (Or.inl he))
  have ha18 : a≠18 := fun he => hn (Or.inr (Or.inr he))
  have hm := N228ReturningRootPairs.OpeningHeads.bad_head_checked
    ⟨a,by omega⟩ ha8 ha17 ha18
  have h0 : HasPrefix N228ReturningRootPairs.OpeningHeads.bad0 (W 0) :=
    ⟨[a],hm,T,hroot⟩
  have h1 := transfer_left 0 (C 0)
    N228ReturningRootPairs.OpeningHeads.bad0 N228ReturningRootPairs.OpeningHeads.bad1
    (W 0) (W 1) (by decide) (by decide)
    (by simpa only [frame0_eq] using N228ReturningRootPairs.OpeningHeads.check0)
    h0 (hE 0 (by decide))
  have h2 := transfer_left 1 (C 1)
    N228ReturningRootPairs.OpeningHeads.bad1 N228ReturningRootPairs.OpeningHeads.bad2
    (W 1) (W 2) (by decide) (by decide)
    (by simpa only [frame1_eq] using N228ReturningRootPairs.OpeningHeads.check1)
    h1 (hE 1 (by decide))
  have h3 := transfer_left 2 (C 2)
    N228ReturningRootPairs.OpeningHeads.bad2 N228ReturningRootPairs.OpeningHeads.bad3
    (W 2) (W 3) (by decide) (by decide)
    (by simpa only [frame2_eq] using N228ReturningRootPairs.OpeningHeads.check2)
    h2 (hE 2 (by decide))
  have h4 := transfer_left 3 (C 3)
    N228ReturningRootPairs.OpeningHeads.bad3 N228ReturningRootPairs.OpeningHeads.bad4
    (W 3) (W 4) (by decide) (by decide)
    (by simpa only [frame3_eq] using N228ReturningRootPairs.OpeningHeads.check3)
    h3 (hE 3 (by decide))
  obtain ⟨S,hS,_,_⟩ := h4
  exact List.not_mem_nil hS

/-- At every independent lap root, a nonempty actual neutral free LEFT cap
starts with 8,17,or18. Its physical prefix guards remain part of LeftCaps228. -/
theorem leftCaps228_root_head (P : Nat → List Nat) (hL : LeftCaps228 P)
    (k : Fin 3) (a : Nat) (T : List Nat) (hroot : P (76*k.val)=a::T) :
    a=8 ∨ a=17 ∨ a=18 := by
  apply four_head (lapWord P k) (lapCarry P k) a (T++[9,9])
  · simpa only [lapWord,Nat.add_zero,List.cons_append] using
      congrArg (fun Q => Q++[9,9]) hroot
  · intro t ht
    exact lap_accept P hL k t (by omega)

#print axioms leftCaps228_root_head
end NeutralNineLeftOpening
