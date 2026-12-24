import P196.NeutralNineLeftOpening.Transfer
import P196.N228RootPrefix1741315.Phase12

/-! Actual neutral LEFT transport of the existing 16-edge opening
certificates for prefix [17,4,13,15]. The original finite certificates are
imported unchanged. No original First228 or closing-border premise is used. -/
namespace NeutralNineLeftOpening
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem no_neutral_prefix1741315 (W : Nat → List Nat)
    (C : Nat → Nat) (T : List Nat)
    (hroot : W 0 = [17,4,13,15] ++ T)
    (hE : ∀ t, t<16 →
      Accept (leftFrameAt t (C t)) (W t) (W (t+1))) : False := by
  have h0 : HasPrefix N228RootPrefix1741315.prefixes0 (W 0) :=
    ⟨[17,4,13,15],by decide,T,hroot⟩
  have h1 := transfer_left 0 (C 0)
    N228RootPrefix1741315.prefixes0 N228RootPrefix1741315.prefixes1
    (W 0) (W 1) (by decide) (by decide)
    N228RootPrefix1741315.checked0 h0 (hE 0 (by decide))
  have h2 := transfer_left 1 (C 1)
    N228RootPrefix1741315.prefixes1 N228RootPrefix1741315.prefixes2
    (W 1) (W 2) (by decide) (by decide)
    N228RootPrefix1741315.checked1 h1 (hE 1 (by decide))
  have h3 := transfer_left 2 (C 2)
    N228RootPrefix1741315.prefixes2 N228RootPrefix1741315.prefixes3
    (W 2) (W 3) (by decide) (by decide)
    N228RootPrefix1741315.checked2 h2 (hE 2 (by decide))
  have h4 := transfer_left 3 (C 3)
    N228RootPrefix1741315.prefixes3 N228RootPrefix1741315.prefixes4
    (W 3) (W 4) (by decide) (by decide)
    N228RootPrefix1741315.checked3 h3 (hE 3 (by decide))
  have h5 := transfer_left 4 (C 4)
    N228RootPrefix1741315.prefixes4 N228RootPrefix1741315.prefixes5
    (W 4) (W 5) (by decide) (by decide)
    N228RootPrefix1741315.checked4 h4 (hE 4 (by decide))
  have h6 := transfer_left 5 (C 5)
    N228RootPrefix1741315.prefixes5 N228RootPrefix1741315.prefixes6
    (W 5) (W 6) (by decide) (by decide)
    N228RootPrefix1741315.checked5 h5 (hE 5 (by decide))
  have h7 := transfer_left 6 (C 6)
    N228RootPrefix1741315.prefixes6 N228RootPrefix1741315.prefixes7
    (W 6) (W 7) (by decide) (by decide)
    N228RootPrefix1741315.checked6 h6 (hE 6 (by decide))
  have h8 := transfer_left 7 (C 7)
    N228RootPrefix1741315.prefixes7 N228RootPrefix1741315.prefixes8
    (W 7) (W 8) (by decide) (by decide)
    N228RootPrefix1741315.checked7 h7 (hE 7 (by decide))
  have h9 := transfer_left 8 (C 8)
    N228RootPrefix1741315.prefixes8 N228RootPrefix1741315.prefixes9
    (W 8) (W 9) (by decide) (by decide)
    N228RootPrefix1741315.checked8 h8 (hE 8 (by decide))
  have h10 := transfer_left 9 (C 9)
    N228RootPrefix1741315.prefixes9 N228RootPrefix1741315.prefixes10
    (W 9) (W 10) (by decide) (by decide)
    N228RootPrefix1741315.checked9 h9 (hE 9 (by decide))
  have h11 := transfer_left 10 (C 10)
    N228RootPrefix1741315.prefixes10 N228RootPrefix1741315.prefixes11
    (W 10) (W 11) (by decide) (by decide)
    N228RootPrefix1741315.checked10 h10 (hE 10 (by decide))
  have h12 := transfer_left 11 (C 11)
    N228RootPrefix1741315.prefixes11 N228RootPrefix1741315.prefixes12
    (W 11) (W 12) (by decide) (by decide)
    N228RootPrefix1741315.checked11 h11 (hE 11 (by decide))
  have h13 := transfer_left 12 (C 12)
    N228RootPrefix1741315.prefixes12 N228RootPrefix1741315.prefixes13
    (W 12) (W 13) (by decide) (by decide)
    N228RootPrefix1741315.checked12 h12 (hE 12 (by decide))
  have h14 := transfer_left 13 (C 13)
    N228RootPrefix1741315.prefixes13 N228RootPrefix1741315.prefixes14
    (W 13) (W 14) (by decide) (by decide)
    N228RootPrefix1741315.checked13 h13 (hE 13 (by decide))
  have h15 := transfer_left 14 (C 14)
    N228RootPrefix1741315.prefixes14 N228RootPrefix1741315.prefixes15
    (W 14) (W 15) (by decide) (by decide)
    N228RootPrefix1741315.checked14 h14 (hE 14 (by decide))
  have h16 := transfer_left 15 (C 15)
    N228RootPrefix1741315.prefixes15 N228RootPrefix1741315.prefixes16
    (W 15) (W 16) (by decide) (by decide)
    N228RootPrefix1741315.checked15 h15 (hE 15 (by decide))
  obtain ⟨S,hS,_,_⟩ := h16
  exact List.not_mem_nil hS

/-- Each independently indexed actual neutral LEFT root excludes this
four-cell free prefix. True carries, both padded nines and full physical
acceptance are inherited from the same original LeftCaps228 stream. -/
theorem leftCaps228_no_prefix1741315 (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (T : List Nat) :
    P (76*k.val) ≠ [17,4,13,15] ++ T := by
  intro hroot
  apply no_neutral_prefix1741315 (lapWord P k) (lapCarry P k) (T++[9,9])
  · simpa only [lapWord,Nat.add_zero,List.append_assoc] using
      congrArg (fun Q => Q++[9,9]) hroot
  · intro t ht
    exact lap_accept P hL k t (by omega)

#print axioms leftCaps228_no_prefix1741315
end NeutralNineLeftOpening
