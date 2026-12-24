import P196.NeutralNineLeftOpening.Transfer
import P196.N228RootPrefix174133.Basic

/-!
Actual neutral LEFT consumers of the existing174132/174133 indexed certificates.
All finite tables and their soundness proofs remain imported unchanged. The two
paths share the phase12 family and the same actual eleven-edge finish.
-/
namespace NeutralNineLeftOpening
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem indexed_left (t c : Nat) (S D : List (List Nat))
    (I : List (Nat × Nat)) (Q Z : List Nat)
    (geom : RenewalPrefixBarrier.Geometry (tableFrame (t%76)))
    (lens : S.all (fun U => decide
      ((tableFrame (t%76)).targetLeft.length ≤ U.length)) = true)
    (cert : N228IndexedPrefixCertificate.check (tableFrame (t%76)) D S I = true)
    (hp : HasPrefix S Q) (hE : Accept (leftFrameAt t c) Q Z) :
    HasPrefix D Z :=
  transfer_left t c S D Q Z geom lens
    (N228IndexedPrefixCertificate.sound (tableFrame (t%76)) D S I cert) hp hE

private theorem finish_twelve (W : Nat → List Nat) (C : Nat → Nat)
    (h12 : HasPrefix N228RootPrefix174132.prefixes12 (W 12))
    (hE : ∀ t, t<23 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) :
    False := by
  have h13 := indexed_left 12 (C 12)
    N228RootPrefix174132.prefixes12 N228RootPrefix174132.prefixes13
    N228RootPrefix174132.indices12 (W 12) (W 13) (by decide) (by decide)
    N228RootPrefix174132.indexed12 h12 (hE 12 (by decide))
  have h14 := indexed_left 13 (C 13)
    N228RootPrefix174132.prefixes13 N228RootPrefix174132.prefixes14
    N228RootPrefix174132.indices13 (W 13) (W 14) (by decide) (by decide)
    N228RootPrefix174132.indexed13 h13 (hE 13 (by decide))
  have h15 := indexed_left 14 (C 14)
    N228RootPrefix174132.prefixes14 N228RootPrefix174132.prefixes15
    N228RootPrefix174132.indices14 (W 14) (W 15) (by decide) (by decide)
    N228RootPrefix174132.indexed14 h14 (hE 14 (by decide))
  have h16 := indexed_left 15 (C 15)
    N228RootPrefix174132.prefixes15 N228RootPrefix174132.prefixes16
    N228RootPrefix174132.indices15 (W 15) (W 16) (by decide) (by decide)
    N228RootPrefix174132.indexed15 h15 (hE 15 (by decide))
  have h17 := indexed_left 16 (C 16)
    N228RootPrefix174132.prefixes16 N228RootPrefix174132.prefixes17
    N228RootPrefix174132.indices16 (W 16) (W 17) (by decide) (by decide)
    N228RootPrefix174132.indexed16 h16 (hE 16 (by decide))
  have h18 := indexed_left 17 (C 17)
    N228RootPrefix174132.prefixes17 N228RootPrefix174132.prefixes18
    N228RootPrefix174132.indices17 (W 17) (W 18) (by decide) (by decide)
    N228RootPrefix174132.indexed17 h17 (hE 17 (by decide))
  have h19 := indexed_left 18 (C 18)
    N228RootPrefix174132.prefixes18 N228RootPrefix174132.prefixes19
    N228RootPrefix174132.indices18 (W 18) (W 19) (by decide) (by decide)
    N228RootPrefix174132.indexed18 h18 (hE 18 (by decide))
  have h20 := indexed_left 19 (C 19)
    N228RootPrefix174132.prefixes19 N228RootPrefix174132.prefixes20
    N228RootPrefix174132.indices19 (W 19) (W 20) (by decide) (by decide)
    N228RootPrefix174132.indexed19 h19 (hE 19 (by decide))
  have h21 := indexed_left 20 (C 20)
    N228RootPrefix174132.prefixes20 N228RootPrefix174132.prefixes21
    N228RootPrefix174132.indices20 (W 20) (W 21) (by decide) (by decide)
    N228RootPrefix174132.indexed20 h20 (hE 20 (by decide))
  have h22 := indexed_left 21 (C 21)
    N228RootPrefix174132.prefixes21 N228RootPrefix174132.prefixes22
    N228RootPrefix174132.indices21 (W 21) (W 22) (by decide) (by decide)
    N228RootPrefix174132.indexed21 h21 (hE 21 (by decide))
  have h23 := indexed_left 22 (C 22)
    N228RootPrefix174132.prefixes22 N228RootPrefix174132.prefixes23
    N228RootPrefix174132.indices22 (W 22) (W 23) (by decide) (by decide)
    N228RootPrefix174132.indexed22 h22 (hE 22 (by decide))
  obtain ⟨S,hS,_,_⟩ := h23
  exact List.not_mem_nil hS

private theorem no_four_2 (W : Nat → List Nat) (C : Nat → Nat)
    (T : List Nat) (hroot : W 0=[17,4,13,2]++T)
    (hE : ∀ t, t<23 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) :
    False := by
  have h0 : HasPrefix N228RootPrefix174132.prefixes0 (W 0) :=
    ⟨[17,4,13,2],by decide,T,hroot⟩
  have h1 := indexed_left 0 (C 0)
    N228RootPrefix174132.prefixes0 N228RootPrefix174132.prefixes1
    N228RootPrefix174132.indices0 (W 0) (W 1) (by decide) (by decide)
    N228RootPrefix174132.indexed0 h0 (hE 0 (by decide))
  have h2 := indexed_left 1 (C 1)
    N228RootPrefix174132.prefixes1 N228RootPrefix174132.prefixes2
    N228RootPrefix174132.indices1 (W 1) (W 2) (by decide) (by decide)
    N228RootPrefix174132.indexed1 h1 (hE 1 (by decide))
  have h3 := indexed_left 2 (C 2)
    N228RootPrefix174132.prefixes2 N228RootPrefix174132.prefixes3
    N228RootPrefix174132.indices2 (W 2) (W 3) (by decide) (by decide)
    N228RootPrefix174132.indexed2 h2 (hE 2 (by decide))
  have h4 := indexed_left 3 (C 3)
    N228RootPrefix174132.prefixes3 N228RootPrefix174132.prefixes4
    N228RootPrefix174132.indices3 (W 3) (W 4) (by decide) (by decide)
    N228RootPrefix174132.indexed3 h3 (hE 3 (by decide))
  have h5 := indexed_left 4 (C 4)
    N228RootPrefix174132.prefixes4 N228RootPrefix174132.prefixes5
    N228RootPrefix174132.indices4 (W 4) (W 5) (by decide) (by decide)
    N228RootPrefix174132.indexed4 h4 (hE 4 (by decide))
  have h6 := indexed_left 5 (C 5)
    N228RootPrefix174132.prefixes5 N228RootPrefix174132.prefixes6
    N228RootPrefix174132.indices5 (W 5) (W 6) (by decide) (by decide)
    N228RootPrefix174132.indexed5 h5 (hE 5 (by decide))
  have h7 := indexed_left 6 (C 6)
    N228RootPrefix174132.prefixes6 N228RootPrefix174132.prefixes7
    N228RootPrefix174132.indices6 (W 6) (W 7) (by decide) (by decide)
    N228RootPrefix174132.indexed6 h6 (hE 6 (by decide))
  have h8 := indexed_left 7 (C 7)
    N228RootPrefix174132.prefixes7 N228RootPrefix174132.prefixes8
    N228RootPrefix174132.indices7 (W 7) (W 8) (by decide) (by decide)
    N228RootPrefix174132.indexed7 h7 (hE 7 (by decide))
  have h9 := indexed_left 8 (C 8)
    N228RootPrefix174132.prefixes8 N228RootPrefix174132.prefixes9
    N228RootPrefix174132.indices8 (W 8) (W 9) (by decide) (by decide)
    N228RootPrefix174132.indexed8 h8 (hE 8 (by decide))
  have h10 := indexed_left 9 (C 9)
    N228RootPrefix174132.prefixes9 N228RootPrefix174132.prefixes10
    N228RootPrefix174132.indices9 (W 9) (W 10) (by decide) (by decide)
    N228RootPrefix174132.indexed9 h9 (hE 9 (by decide))
  have h11 := indexed_left 10 (C 10)
    N228RootPrefix174132.prefixes10 N228RootPrefix174132.prefixes11
    N228RootPrefix174132.indices10 (W 10) (W 11) (by decide) (by decide)
    N228RootPrefix174132.indexed10 h10 (hE 10 (by decide))
  have h12 := indexed_left 11 (C 11)
    N228RootPrefix174132.prefixes11 N228RootPrefix174132.prefixes12
    N228RootPrefix174132.indices11 (W 11) (W 12) (by decide) (by decide)
    N228RootPrefix174132.indexed11 h11 (hE 11 (by decide))
  exact finish_twelve W C h12 hE

private theorem no_four_3 (W : Nat → List Nat) (C : Nat → Nat)
    (T : List Nat) (hroot : W 0=[17,4,13,3]++T)
    (hE : ∀ t, t<23 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) :
    False := by
  have h0 : HasPrefix N228RootPrefix174133.prefixes0 (W 0) :=
    ⟨[17,4,13,3],by decide,T,hroot⟩
  have h1 := indexed_left 0 (C 0)
    N228RootPrefix174133.prefixes0 N228RootPrefix174133.prefixes1
    N228RootPrefix174133.indices0 (W 0) (W 1) (by decide) (by decide)
    N228RootPrefix174133.indexed0 h0 (hE 0 (by decide))
  have h2 := indexed_left 1 (C 1)
    N228RootPrefix174133.prefixes1 N228RootPrefix174133.prefixes2
    N228RootPrefix174133.indices1 (W 1) (W 2) (by decide) (by decide)
    N228RootPrefix174133.indexed1 h1 (hE 1 (by decide))
  have h3 := indexed_left 2 (C 2)
    N228RootPrefix174133.prefixes2 N228RootPrefix174133.prefixes3
    N228RootPrefix174133.indices2 (W 2) (W 3) (by decide) (by decide)
    N228RootPrefix174133.indexed2 h2 (hE 2 (by decide))
  have h4 := indexed_left 3 (C 3)
    N228RootPrefix174133.prefixes3 N228RootPrefix174133.prefixes4
    N228RootPrefix174133.indices3 (W 3) (W 4) (by decide) (by decide)
    N228RootPrefix174133.indexed3 h3 (hE 3 (by decide))
  have h5 := indexed_left 4 (C 4)
    N228RootPrefix174133.prefixes4 N228RootPrefix174133.prefixes5
    N228RootPrefix174133.indices4 (W 4) (W 5) (by decide) (by decide)
    N228RootPrefix174133.indexed4 h4 (hE 4 (by decide))
  have h6 := indexed_left 5 (C 5)
    N228RootPrefix174133.prefixes5 N228RootPrefix174133.prefixes6
    N228RootPrefix174133.indices5 (W 5) (W 6) (by decide) (by decide)
    N228RootPrefix174133.indexed5 h5 (hE 5 (by decide))
  have h7 := indexed_left 6 (C 6)
    N228RootPrefix174133.prefixes6 N228RootPrefix174133.prefixes7
    N228RootPrefix174133.indices6 (W 6) (W 7) (by decide) (by decide)
    N228RootPrefix174133.indexed6 h6 (hE 6 (by decide))
  have h8 := indexed_left 7 (C 7)
    N228RootPrefix174133.prefixes7 N228RootPrefix174133.prefixes8
    N228RootPrefix174133.indices7 (W 7) (W 8) (by decide) (by decide)
    N228RootPrefix174133.indexed7 h7 (hE 7 (by decide))
  have h9 := indexed_left 8 (C 8)
    N228RootPrefix174133.prefixes8 N228RootPrefix174133.prefixes9
    N228RootPrefix174133.indices8 (W 8) (W 9) (by decide) (by decide)
    N228RootPrefix174133.indexed8 h8 (hE 8 (by decide))
  have h10 := indexed_left 9 (C 9)
    N228RootPrefix174133.prefixes9 N228RootPrefix174133.prefixes10
    N228RootPrefix174133.indices9 (W 9) (W 10) (by decide) (by decide)
    N228RootPrefix174133.indexed9 h9 (hE 9 (by decide))
  have h11 := indexed_left 10 (C 10)
    N228RootPrefix174133.prefixes10 N228RootPrefix174133.prefixes11
    N228RootPrefix174133.indices10 (W 10) (W 11) (by decide) (by decide)
    N228RootPrefix174133.indexed10 h10 (hE 10 (by decide))
  have h12 := indexed_left 11 (C 11)
    N228RootPrefix174133.prefixes11 N228RootPrefix174133.prefixes12
    N228RootPrefix174133.indices11 (W 11) (W 12) (by decide) (by decide)
    N228RootPrefix174133.indexed11 h11 (hE 11 (by decide))
  have h12old : HasPrefix N228RootPrefix174132.prefixes12 (W 12) := by
    simpa only [N228RootPrefix174133.prefixes12_eq_old] using h12
  exact finish_twelve W C h12old hE

/-- The actual neutral free LEFT cap avoids174132 at each independent lap
root, with arbitrary remaining suffix and no RIGHT or chosen-carry premise. -/
theorem leftCaps228_no_prefix174132 (P : Nat → List Nat) (hL : LeftCaps228 P)
    (k : Fin 3) (T : List Nat) : P (76*k.val) ≠ [17,4,13,2]++T := by
  intro hroot
  apply no_four_2 (lapWord P k) (lapCarry P k) (T++[9,9])
  · simpa only [lapWord,Nat.add_zero,List.append_assoc] using
      congrArg (fun Q => Q++[9,9]) hroot
  · intro t ht
    exact lap_accept P hL k t (by omega)

theorem leftCaps228_take4_ne_prefix174132 (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) :
    (P (76*k.val)).take 4 ≠ [17,4,13,2] := by
  intro he
  apply leftCaps228_no_prefix174132 P hL k ((P (76*k.val)).drop 4)
  simpa only [he] using (List.take_append_drop 4 (P (76*k.val))).symm

/-- The actual neutral free LEFT cap avoids174133 at each independent lap
root, with arbitrary remaining suffix and no RIGHT or chosen-carry premise. -/
theorem leftCaps228_no_prefix174133 (P : Nat → List Nat) (hL : LeftCaps228 P)
    (k : Fin 3) (T : List Nat) : P (76*k.val) ≠ [17,4,13,3]++T := by
  intro hroot
  apply no_four_3 (lapWord P k) (lapCarry P k) (T++[9,9])
  · simpa only [lapWord,Nat.add_zero,List.append_assoc] using
      congrArg (fun Q => Q++[9,9]) hroot
  · intro t ht
    exact lap_accept P hL k t (by omega)

theorem leftCaps228_take4_ne_prefix174133 (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) :
    (P (76*k.val)).take 4 ≠ [17,4,13,3] := by
  intro he
  apply leftCaps228_no_prefix174133 P hL k ((P (76*k.val)).drop 4)
  simpa only [he] using (List.take_append_drop 4 (P (76*k.val))).symm

#print axioms leftCaps228_no_prefix174132
#print axioms leftCaps228_no_prefix174133
#print axioms leftCaps228_take4_ne_prefix174132
#print axioms leftCaps228_take4_ne_prefix174133
end NeutralNineLeftOpening
