import P196.NeutralNineLeftOpening.Prefix17413
import P196.N228RootPrefix174135.Basic
import Lean

/-!
Actual neutral LEFT consumer of the existing opening certificates for
[17,4,13,5,w], with the explicit premise w <= 2. The original whole-prefix
closing-border bound is not used. The two opening paths meet at the SAME
phase5 word; phases12..22 reuse the accepted neutral finish unchanged.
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

private theorem indexed_left_174135 (t c : Nat) (S D : List (List Nat))
    (I : List (Nat × Nat)) (Q Z : List Nat)
    (geom : RenewalPrefixBarrier.Geometry (tableFrame (t%76)))
    (lens : S.all (fun U => decide
      ((tableFrame (t%76)).targetLeft.length ≤ U.length)) = true)
    (cert : N228IndexedPrefixCertificate.check (tableFrame (t%76)) D S I = true)
    (hp : HasPrefix S Q) (hE : Accept (leftFrameAt t c) Q Z) :
    HasPrefix D Z :=
  transfer_left t c S D Q Z geom lens
    (N228IndexedPrefixCertificate.sound (tableFrame (t%76)) D S I cert) hp hE

/-- Exact alias of the accepted neutral phase12 finish. Private naming uses
Lean4.19 mkPrivateNameCore; the imported statement remains kernel-checked. -/
private theorem finish_twelve_174135 :
    ∀ (W : Nat → List Nat) (C : Nat → Nat),
      HasPrefix N228RootPrefix174132.prefixes12 (W 12) →
      (∀ t, t<23 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) →
      False := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineLeftOpening.Prefix17413
      `NeutralNineLeftOpening.finish_twelve
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem finish_from_five_174135 (W : Nat → List Nat) (C : Nat → Nat)
    (h5 : HasPrefix N228RootPrefix174133.prefixes5 (W 5))
    (hE : ∀ t, t<23 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) :
    False := by
  have h6 := indexed_left_174135 5 (C 5)
    N228RootPrefix174133.prefixes5 N228RootPrefix174133.prefixes6
    N228RootPrefix174133.indices5 (W 5) (W 6) (by decide) (by decide)
    N228RootPrefix174133.indexed5 h5 (hE 5 (by decide))
  have h7 := indexed_left_174135 6 (C 6)
    N228RootPrefix174133.prefixes6 N228RootPrefix174133.prefixes7
    N228RootPrefix174133.indices6 (W 6) (W 7) (by decide) (by decide)
    N228RootPrefix174133.indexed6 h6 (hE 6 (by decide))
  have h8 := indexed_left_174135 7 (C 7)
    N228RootPrefix174133.prefixes7 N228RootPrefix174133.prefixes8
    N228RootPrefix174133.indices7 (W 7) (W 8) (by decide) (by decide)
    N228RootPrefix174133.indexed7 h7 (hE 7 (by decide))
  have h9 := indexed_left_174135 8 (C 8)
    N228RootPrefix174133.prefixes8 N228RootPrefix174133.prefixes9
    N228RootPrefix174133.indices8 (W 8) (W 9) (by decide) (by decide)
    N228RootPrefix174133.indexed8 h8 (hE 8 (by decide))
  have h10 := indexed_left_174135 9 (C 9)
    N228RootPrefix174133.prefixes9 N228RootPrefix174133.prefixes10
    N228RootPrefix174133.indices9 (W 9) (W 10) (by decide) (by decide)
    N228RootPrefix174133.indexed9 h9 (hE 9 (by decide))
  have h11 := indexed_left_174135 10 (C 10)
    N228RootPrefix174133.prefixes10 N228RootPrefix174133.prefixes11
    N228RootPrefix174133.indices10 (W 10) (W 11) (by decide) (by decide)
    N228RootPrefix174133.indexed10 h10 (hE 10 (by decide))
  have h12 := indexed_left_174135 11 (C 11)
    N228RootPrefix174133.prefixes11 N228RootPrefix174133.prefixes12
    N228RootPrefix174133.indices11 (W 11) (W 12) (by decide) (by decide)
    N228RootPrefix174133.indexed11 h11 (hE 11 (by decide))
  have h12old : HasPrefix N228RootPrefix174132.prefixes12 (W 12) := by
    simpa only [N228RootPrefix174133.prefixes12_eq_old] using h12
  exact finish_twelve_174135 W C h12old hE

private theorem no_neutral_low_174135 (W : Nat → List Nat) (C : Nat → Nat)
    (h0 : HasPrefix N228RootPrefix174135.prefixes0 (W 0))
    (hE : ∀ t, t<23 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) :
    False := by
  have h1 := transfer_left 0 (C 0)
    N228RootPrefix174135.prefixes0 N228RootPrefix174135.prefixes1
    (W 0) (W 1) (by decide) (by decide)
    N228RootPrefix174135.checked0 h0 (hE 0 (by decide))
  have h2 := transfer_left 1 (C 1)
    N228RootPrefix174135.prefixes1 N228RootPrefix174135.prefixes2
    (W 1) (W 2) (by decide) (by decide)
    N228RootPrefix174135.checked1 h1 (hE 1 (by decide))
  have h3 := transfer_left 2 (C 2)
    N228RootPrefix174135.prefixes2 N228RootPrefix174135.prefixes3
    (W 2) (W 3) (by decide) (by decide)
    N228RootPrefix174135.checked2 h2 (hE 2 (by decide))
  have h4 := transfer_left 3 (C 3)
    N228RootPrefix174135.prefixes3 N228RootPrefix174135.prefixes4
    (W 3) (W 4) (by decide) (by decide)
    N228RootPrefix174135.checked3 h3 (hE 3 (by decide))
  have h5 := transfer_left 4 (C 4)
    N228RootPrefix174135.prefixes4 N228RootPrefix174133.prefixes5
    (W 4) (W 5) (by decide) (by decide)
    N228RootPrefix174135.checked4 h4 (hE 4 (by decide))
  exact finish_from_five_174135 W C h5 hE

private theorem no_neutral_two_174135 (W : Nat → List Nat) (C : Nat → Nat)
    (T : List Nat) (hroot : W 0 = [17,4,13,5,2] ++ T)
    (hE : ∀ t, t<23 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) :
    False := by
  have h0 : HasPrefix N228RootPrefix174135.two0 (W 0) :=
    ⟨[17,4,13,5,2],by decide,T,hroot⟩
  have h1 := transfer_left 0 (C 0)
    N228RootPrefix174135.two0 N228RootPrefix1741314.low1
    (W 0) (W 1) (by decide) (by decide)
    N228RootPrefix174135.two_checked0 h0 (hE 0 (by decide))
  have h2 := indexed_left_174135 1 (C 1)
    N228RootPrefix1741314.low1 N228RootPrefix1741314.low2
    N228RootPrefix1741314.low1Indices (W 1) (W 2) (by decide) (by decide)
    N228RootPrefix1741314.low1_checked h1 (hE 1 (by decide))
  have h3 := indexed_left_174135 2 (C 2)
    N228RootPrefix1741314.low2 N228RootPrefix1741314.low3
    N228RootPrefix1741314.low2Indices (W 2) (W 3) (by decide) (by decide)
    N228RootPrefix1741314.low2_checked h2 (hE 2 (by decide))
  have h4 := indexed_left_174135 3 (C 3)
    N228RootPrefix1741314.low3 N228RootPrefix1741314.low4
    N228RootPrefix1741314.low3Indices (W 3) (W 4) (by decide) (by decide)
    N228RootPrefix1741314.low3_checked h3 (hE 3 (by decide))
  have h5 := indexed_left_174135 4 (C 4)
    N228RootPrefix1741314.low4 N228RootPrefix174133.prefixes5
    N228RootPrefix1741314.low4Indices (W 4) (W 5) (by decide) (by decide)
    N228RootPrefix1741314.low4_checked h4 (hE 4 (by decide))
  exact finish_from_five_174135 W C h5 hE

private theorem no_neutral_174135_low (W : Nat → List Nat) (C : Nat → Nat)
    (w : Nat) (T : List Nat) (hw : w≤2)
    (hroot : W 0 = [17,4,13,5,w] ++ T)
    (hE : ∀ t, t<23 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) :
    False := by
  have hc : w=0 ∨ w=1 ∨ w=2 := by omega
  rcases hc with rfl | rfl | rfl
  · exact no_neutral_low_174135 W C
      ⟨[17,4,13,5,0],by decide,T,hroot⟩ hE
  · exact no_neutral_low_174135 W C
      ⟨[17,4,13,5,1],by decide,T,hroot⟩ hE
  · exact no_neutral_two_174135 W C T hroot hE

/-- Each independently indexed actual neutral LEFT root excludes the
five-cell prefix [17,4,13,5,w] when w <= 2. The remaining suffix is arbitrary;
both padded nines, true lap carries and full physical acceptance are retained.
This statement neither derives the fifth-cell bound nor uses a RIGHT cap. -/
theorem leftCaps228_no_prefix174135_low (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (w : Nat) (T : List Nat) (hw : w≤2) :
    P (76*k.val) ≠ [17,4,13,5,w] ++ T := by
  intro hroot
  apply no_neutral_174135_low (lapWord P k) (lapCarry P k) w (T++[9,9]) hw
  · simpa only [lapWord,Nat.add_zero,List.append_assoc] using
      congrArg (fun Q => Q++[9,9]) hroot
  · intro t ht
    exact lap_accept P hL k t (by omega)

#print axioms leftCaps228_no_prefix174135_low
end NeutralNineLeftOpening
