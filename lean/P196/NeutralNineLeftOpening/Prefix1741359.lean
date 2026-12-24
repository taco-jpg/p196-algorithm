import P196.NeutralNineLeftOpening.Transfer
import P196.N228RootPrefix1741359.Phase16

/-! Actual-neutral LEFT consumer of the already checked1741359 chain.
No indexed certificate, finite table, or original return theorem is reproved.
The original target family shortens at phase19 and joins174132 exactly. -/
namespace NeutralNineLeftOpening
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge NeutralNineLeftCharge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem no_left1741359 (W : Nat → List Nat) (C : Nat → Nat)
    (T : List Nat) (hroot : W 0=[17,4,13,5,9]++T)
    (hE : ∀ t, t<23 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) :
    False := by
  have h0 : HasPrefix N228RootPrefix1741359.prefixes0 (W 0) :=
    ⟨[17,4,13,5,9],by decide,T,hroot⟩
  have h1 := transfer_left 0 (C 0)
    N228RootPrefix1741359.prefixes0 N228RootPrefix1741359.prefixes1 (W 0) (W 1)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 0)
      N228RootPrefix1741359.prefixes1 N228RootPrefix1741359.prefixes0
      N228RootPrefix1741359.indices0 N228RootPrefix1741359.indexed0) h0 (hE 0 (by decide))
  have h2 := transfer_left 1 (C 1)
    N228RootPrefix1741359.prefixes1 N228RootPrefix1741359.prefixes2 (W 1) (W 2)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 1)
      N228RootPrefix1741359.prefixes2 N228RootPrefix1741359.prefixes1
      N228RootPrefix1741359.indices1 N228RootPrefix1741359.indexed1) h1 (hE 1 (by decide))
  have h3 := transfer_left 2 (C 2)
    N228RootPrefix1741359.prefixes2 N228RootPrefix1741359.prefixes3 (W 2) (W 3)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 2)
      N228RootPrefix1741359.prefixes3 N228RootPrefix1741359.prefixes2
      N228RootPrefix1741359.indices2 N228RootPrefix1741359.indexed2) h2 (hE 2 (by decide))
  have h4 := transfer_left 3 (C 3)
    N228RootPrefix1741359.prefixes3 N228RootPrefix1741359.prefixes4 (W 3) (W 4)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 3)
      N228RootPrefix1741359.prefixes4 N228RootPrefix1741359.prefixes3
      N228RootPrefix1741359.indices3 N228RootPrefix1741359.indexed3) h3 (hE 3 (by decide))
  have h5 := transfer_left 4 (C 4)
    N228RootPrefix1741359.prefixes4 N228RootPrefix1741359.prefixes5 (W 4) (W 5)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 4)
      N228RootPrefix1741359.prefixes5 N228RootPrefix1741359.prefixes4
      N228RootPrefix1741359.indices4 N228RootPrefix1741359.indexed4) h4 (hE 4 (by decide))
  have h6 := transfer_left 5 (C 5)
    N228RootPrefix1741359.prefixes5 N228RootPrefix1741359.prefixes6 (W 5) (W 6)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 5)
      N228RootPrefix1741359.prefixes6 N228RootPrefix1741359.prefixes5
      N228RootPrefix1741359.indices5 N228RootPrefix1741359.indexed5) h5 (hE 5 (by decide))
  have h7 := transfer_left 6 (C 6)
    N228RootPrefix1741359.prefixes6 N228RootPrefix1741359.prefixes7 (W 6) (W 7)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 6)
      N228RootPrefix1741359.prefixes7 N228RootPrefix1741359.prefixes6
      N228RootPrefix1741359.indices6 N228RootPrefix1741359.indexed6) h6 (hE 6 (by decide))
  have h8 := transfer_left 7 (C 7)
    N228RootPrefix1741359.prefixes7 N228RootPrefix1741359.prefixes8 (W 7) (W 8)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 7)
      N228RootPrefix1741359.prefixes8 N228RootPrefix1741359.prefixes7
      N228RootPrefix1741359.indices7 N228RootPrefix1741359.indexed7) h7 (hE 7 (by decide))
  have h9 := transfer_left 8 (C 8)
    N228RootPrefix1741359.prefixes8 N228RootPrefix1741359.prefixes9 (W 8) (W 9)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 8)
      N228RootPrefix1741359.prefixes9 N228RootPrefix1741359.prefixes8
      N228RootPrefix1741359.indices8 N228RootPrefix1741359.indexed8) h8 (hE 8 (by decide))
  have h10 := transfer_left 9 (C 9)
    N228RootPrefix1741359.prefixes9 N228RootPrefix1741359.prefixes10 (W 9) (W 10)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 9)
      N228RootPrefix1741359.prefixes10 N228RootPrefix1741359.prefixes9
      N228RootPrefix1741359.indices9 N228RootPrefix1741359.indexed9) h9 (hE 9 (by decide))
  have h11 := transfer_left 10 (C 10)
    N228RootPrefix1741359.prefixes10 N228RootPrefix1741359.prefixes11 (W 10) (W 11)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 10)
      N228RootPrefix1741359.prefixes11 N228RootPrefix1741359.prefixes10
      N228RootPrefix1741359.indices10 N228RootPrefix1741359.indexed10) h10 (hE 10 (by decide))
  have h12 := transfer_left 11 (C 11)
    N228RootPrefix1741359.prefixes11 N228RootPrefix1741359.prefixes12 (W 11) (W 12)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 11)
      N228RootPrefix1741359.prefixes12 N228RootPrefix1741359.prefixes11
      N228RootPrefix1741359.indices11 N228RootPrefix1741359.indexed11) h11 (hE 11 (by decide))
  have h13 := transfer_left 12 (C 12)
    N228RootPrefix1741359.prefixes12 N228RootPrefix1741359.prefixes13 (W 12) (W 13)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 12)
      N228RootPrefix1741359.prefixes13 N228RootPrefix1741359.prefixes12
      N228RootPrefix1741359.indices12 N228RootPrefix1741359.indexed12) h12 (hE 12 (by decide))
  have h14 := transfer_left 13 (C 13)
    N228RootPrefix1741359.prefixes13 N228RootPrefix1741359.prefixes14 (W 13) (W 14)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 13)
      N228RootPrefix1741359.prefixes14 N228RootPrefix1741359.prefixes13
      N228RootPrefix1741359.indices13 N228RootPrefix1741359.indexed13) h13 (hE 13 (by decide))
  have h15 := transfer_left 14 (C 14)
    N228RootPrefix1741359.prefixes14 N228RootPrefix1741359.prefixes15 (W 14) (W 15)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 14)
      N228RootPrefix1741359.prefixes15 N228RootPrefix1741359.prefixes14
      N228RootPrefix1741359.indices14 N228RootPrefix1741359.indexed14) h14 (hE 14 (by decide))
  have h16 := transfer_left 15 (C 15)
    N228RootPrefix1741359.prefixes15 N228RootPrefix1741359.prefixes16 (W 15) (W 16)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 15)
      N228RootPrefix1741359.prefixes16 N228RootPrefix1741359.prefixes15
      N228RootPrefix1741359.indices15 N228RootPrefix1741359.indexed15) h15 (hE 15 (by decide))
  have h17 := transfer_left 16 (C 16)
    N228RootPrefix1741359.prefixes16 N228RootPrefix1741359.prefixes17 (W 16) (W 17)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 16)
      N228RootPrefix1741359.prefixes17 N228RootPrefix1741359.prefixes16
      N228RootPrefix1741359.indices16 N228RootPrefix1741359.indexed16) h16 (hE 16 (by decide))
  have h18 := transfer_left 17 (C 17)
    N228RootPrefix1741359.prefixes17 N228RootPrefix1741359.prefixes18 (W 17) (W 18)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 17)
      N228RootPrefix1741359.prefixes18 N228RootPrefix1741359.prefixes17
      N228RootPrefix1741359.indices17 N228RootPrefix1741359.indexed17) h17 (hE 17 (by decide))
  have h19 := transfer_left 18 (C 18)
    N228RootPrefix1741359.prefixes18 N228RootPrefix1741359.prefixes19 (W 18) (W 19)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 18)
      N228RootPrefix1741359.prefixes19 N228RootPrefix1741359.prefixes18
      N228RootPrefix1741359.indices18 N228RootPrefix1741359.indexed18) h18 (hE 18 (by decide))
  have h20 := transfer_left 19 (C 19)
    N228RootPrefix1741359.prefixes19 N228RootPrefix174132.prefixes20 (W 19) (W 20)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 19)
      N228RootPrefix174132.prefixes20 N228RootPrefix1741359.prefixes19
      N228RootPrefix1741359.indices19 N228RootPrefix1741359.indexed19) h19 (hE 19 (by decide))
  have h21 := transfer_left 20 (C 20)
    N228RootPrefix174132.prefixes20 N228RootPrefix174132.prefixes21 (W 20) (W 21)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 20)
      N228RootPrefix174132.prefixes21 N228RootPrefix174132.prefixes20
      N228RootPrefix174132.indices20 N228RootPrefix174132.indexed20) h20 (hE 20 (by decide))
  have h22 := transfer_left 21 (C 21)
    N228RootPrefix174132.prefixes21 N228RootPrefix174132.prefixes22 (W 21) (W 22)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 21)
      N228RootPrefix174132.prefixes22 N228RootPrefix174132.prefixes21
      N228RootPrefix174132.indices21 N228RootPrefix174132.indexed21) h21 (hE 21 (by decide))
  have h23 := transfer_left 22 (C 22)
    N228RootPrefix174132.prefixes22 N228RootPrefix174132.prefixes23 (W 22) (W 23)
    (by decide) (by decide)
    (N228IndexedPrefixCertificate.sound (tableFrame 22)
      N228RootPrefix174132.prefixes23 N228RootPrefix174132.prefixes22
      N228RootPrefix174132.indices22 N228RootPrefix174132.indexed22) h22 (hE 22 (by decide))
  obtain ⟨S,hS,_,_⟩ := h23
  exact List.not_mem_nil hS

/-- The actual free LEFT word has arbitrary remaining suffix. The three
lap roots retain independent words, true carries and full prefix guards. -/
theorem leftCaps228_no_prefix1741359 (P : Nat → List Nat) (hL : LeftCaps228 P)
    (k : Fin 3) (T : List Nat) : P (76*k.val) ≠ [17,4,13,5,9]++T := by
  intro hroot
  apply no_left1741359 (lapWord P k) (lapCarry P k) (T++[9,9])
  · simpa only [lapWord,Nat.add_zero,List.append_assoc] using
      congrArg (fun Q => Q++[9,9]) hroot
  · intro t ht
    exact lap_accept P hL k t (by omega)

theorem leftCaps228_take5_ne_prefix1741359 (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) :
    (P (76*k.val)).take 5 ≠ [17,4,13,5,9] := by
  intro he
  apply leftCaps228_no_prefix1741359 P hL k ((P (76*k.val)).drop 5)
  simpa only [he] using (List.take_append_drop 5 (P (76*k.val))).symm

#print axioms leftCaps228_no_prefix1741359
#print axioms leftCaps228_take5_ne_prefix1741359
end NeutralNineLeftOpening
