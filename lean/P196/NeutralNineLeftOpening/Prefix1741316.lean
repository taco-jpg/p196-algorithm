import P196.NeutralNineLeftOpening.Transfer
import P196.N228RootPrefix1741316.Phase08

/-! Actual neutral LEFT transport of the existing 10-edge opening
certificates for prefix [17,4,13,16]. The original finite certificates are
imported unchanged. No original First228 or closing-border premise is used. -/
namespace NeutralNineLeftOpening
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem no_neutral_prefix1741316 (W : Nat → List Nat)
    (C : Nat → Nat) (T : List Nat)
    (hroot : W 0 = [17,4,13,16] ++ T)
    (hE : ∀ t, t<10 →
      Accept (leftFrameAt t (C t)) (W t) (W (t+1))) : False := by
  have h0 : HasPrefix N228RootPrefix1741316.prefixes0 (W 0) :=
    ⟨[17,4,13,16],by decide,T,hroot⟩
  have h1 := transfer_left 0 (C 0)
    N228RootPrefix1741316.prefixes0 N228RootPrefix1741316.prefixes1
    (W 0) (W 1) (by decide) (by decide)
    N228RootPrefix1741316.checked0 h0 (hE 0 (by decide))
  have h2 := transfer_left 1 (C 1)
    N228RootPrefix1741316.prefixes1 N228RootPrefix1741316.prefixes2
    (W 1) (W 2) (by decide) (by decide)
    N228RootPrefix1741316.checked1 h1 (hE 1 (by decide))
  have h3 := transfer_left 2 (C 2)
    N228RootPrefix1741316.prefixes2 N228RootPrefix1741316.prefixes3
    (W 2) (W 3) (by decide) (by decide)
    N228RootPrefix1741316.checked2 h2 (hE 2 (by decide))
  have h4 := transfer_left 3 (C 3)
    N228RootPrefix1741316.prefixes3 N228RootPrefix1741316.prefixes4
    (W 3) (W 4) (by decide) (by decide)
    N228RootPrefix1741316.checked3 h3 (hE 3 (by decide))
  have h5 := transfer_left 4 (C 4)
    N228RootPrefix1741316.prefixes4 N228RootPrefix1741316.prefixes5
    (W 4) (W 5) (by decide) (by decide)
    N228RootPrefix1741316.checked4 h4 (hE 4 (by decide))
  have h6 := transfer_left 5 (C 5)
    N228RootPrefix1741316.prefixes5 N228RootPrefix1741316.prefixes6
    (W 5) (W 6) (by decide) (by decide)
    N228RootPrefix1741316.checked5 h5 (hE 5 (by decide))
  have h7 := transfer_left 6 (C 6)
    N228RootPrefix1741316.prefixes6 N228RootPrefix1741316.prefixes7
    (W 6) (W 7) (by decide) (by decide)
    N228RootPrefix1741316.checked6 h6 (hE 6 (by decide))
  have h8 := transfer_left 7 (C 7)
    N228RootPrefix1741316.prefixes7 N228RootPrefix1741316.prefixes8
    (W 7) (W 8) (by decide) (by decide)
    N228RootPrefix1741316.checked7 h7 (hE 7 (by decide))
  have h9 := transfer_left 8 (C 8)
    N228RootPrefix1741316.prefixes8 N228RootPrefix1741316.prefixes9
    (W 8) (W 9) (by decide) (by decide)
    N228RootPrefix1741316.checked8 h8 (hE 8 (by decide))
  have h10 := transfer_left 9 (C 9)
    N228RootPrefix1741316.prefixes9 N228RootPrefix1741316.prefixes10
    (W 9) (W 10) (by decide) (by decide)
    N228RootPrefix1741316.checked9 h9 (hE 9 (by decide))
  obtain ⟨S,hS,_,_⟩ := h10
  exact List.not_mem_nil hS

/-- Each independently indexed actual neutral LEFT root excludes this
four-cell free prefix. True carries, both padded nines and full physical
acceptance are inherited from the same original LeftCaps228 stream. -/
theorem leftCaps228_no_prefix1741316 (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (T : List Nat) :
    P (76*k.val) ≠ [17,4,13,16] ++ T := by
  intro hroot
  apply no_neutral_prefix1741316 (lapWord P k) (lapCarry P k) (T++[9,9])
  · simpa only [lapWord,Nat.add_zero,List.append_assoc] using
      congrArg (fun Q => Q++[9,9]) hroot
  · intro t ht
    exact lap_accept P hL k t (by omega)

#print axioms leftCaps228_no_prefix1741316
end NeutralNineLeftOpening
