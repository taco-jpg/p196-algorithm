import P196.NeutralNineLeftOpening.Prefix17413
import P196.N228RootPrefix1741310.Basic
import Lean

/-!
Actual neutral LEFT consumers for the opening prefixes [17,4,13,1]
and [17,4,13,10]. The existing extra-row certificates and old indexed
certificates retain the SAME word at each union branch. The accepted
neutral phase12 finish supplies the remaining internal edges.
No original closing-border, width, fixed-carry or RIGHT premise is used.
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

private theorem union_indexed_left_174131 (t c : Nat)
    (S X D E : List (List Nat)) (I : List (Nat × Nat)) (Q Z : List Nat)
    (geom : RenewalPrefixBarrier.Geometry (tableFrame (t%76)))
    (lensS : S.all (fun U => decide
      ((tableFrame (t%76)).targetLeft.length ≤ U.length)) = true)
    (lensX : X.all (fun U => decide
      ((tableFrame (t%76)).targetLeft.length ≤ U.length)) = true)
    (oldCert : N228IndexedPrefixCertificate.check
      (tableFrame (t%76)) D S I = true)
    (newCert : stepCheck (tableFrame (t%76)) X (D++E) = true)
    (hp : HasPrefix (S++X) Q) (hE : Accept (leftFrameAt t c) Q Z) :
    HasPrefix (D++E) Z := by
  rcases N228RootPrefix174131.prefix_union_cases S X Q hp with hOld | hNew
  · exact N228RootPrefix174131.prefix_union_left D E Z
      (transfer_left t c S D Q Z geom lensS
        (N228IndexedPrefixCertificate.sound
          (tableFrame (t%76)) D S I oldCert) hOld hE)
  · exact transfer_left t c X (D++E) Q Z geom lensX newCert hNew hE

/-- Exact alias of the accepted neutral phase12 finish. The imported
statement remains subject to the new consumer's actual kernel gate. -/
private theorem finish_twelve_174131 :
    ∀ (W : Nat → List Nat) (C : Nat → Nat),
      HasPrefix N228RootPrefix174132.prefixes12 (W 12) →
      (∀ t, t<23 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) →
      False := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineLeftOpening.Prefix17413
      `NeutralNineLeftOpening.finish_twelve
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem finish_from_one_174131 (W : Nat → List Nat) (C : Nat → Nat)
    (h1 : HasPrefix N228RootPrefix174131.prefixes1 (W 1))
    (hE : ∀ t, t<23 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) :
    False := by
  have h2 : HasPrefix N228RootPrefix174131.prefixes2 (W 2) :=
    union_indexed_left_174131 1 (C 1)
      N228RootPrefix174139.prefixes1 N228RootPrefix174131.extra1
      N228RootPrefix174139.prefixes2 N228RootPrefix174131.extra2
      N228RootPrefix174139.indices1 (W 1) (W 2)
      (by decide) (by decide) (by decide)
      N228RootPrefix174139.indexed1 N228RootPrefix174131.checked1
      h1 (hE 1 (by decide))
  have h3 : HasPrefix N228RootPrefix174131.prefixes3 (W 3) :=
    union_indexed_left_174131 2 (C 2)
      N228RootPrefix174139.prefixes2 N228RootPrefix174131.extra2
      N228RootPrefix174139.prefixes3 N228RootPrefix174131.extra3
      N228RootPrefix174139.indices2 (W 2) (W 3)
      (by decide) (by decide) (by decide)
      N228RootPrefix174139.indexed2 N228RootPrefix174131.checked2
      h2 (hE 2 (by decide))
  have h4 : HasPrefix N228RootPrefix174131.prefixes4 (W 4) :=
    union_indexed_left_174131 3 (C 3)
      N228RootPrefix174139.prefixes3 N228RootPrefix174131.extra3
      N228RootPrefix174139.prefixes4 N228RootPrefix174131.extra4
      N228RootPrefix174139.indices3 (W 3) (W 4)
      (by decide) (by decide) (by decide)
      N228RootPrefix174139.indexed3 N228RootPrefix174131.checked3
      h3 (hE 3 (by decide))
  have h5 : HasPrefix N228RootPrefix174131.prefixes5 (W 5) :=
    union_indexed_left_174131 4 (C 4)
      N228RootPrefix174139.prefixes4 N228RootPrefix174131.extra4
      N228RootPrefix174139.prefixes5 N228RootPrefix174131.extra5
      N228RootPrefix174139.indices4 (W 4) (W 5)
      (by decide) (by decide) (by decide)
      N228RootPrefix174139.indexed4 N228RootPrefix174131.checked4
      h4 (hE 4 (by decide))
  have h6 : HasPrefix N228RootPrefix174131.prefixes6 (W 6) :=
    union_indexed_left_174131 5 (C 5)
      N228RootPrefix174139.prefixes5 N228RootPrefix174131.extra5
      N228RootPrefix174139.prefixes6 N228RootPrefix174131.extra6
      N228RootPrefix174139.indices5 (W 5) (W 6)
      (by decide) (by decide) (by decide)
      N228RootPrefix174139.indexed5 N228RootPrefix174131.checked5
      h5 (hE 5 (by decide))
  have h7 : HasPrefix N228RootPrefix174131.prefixes7 (W 7) :=
    union_indexed_left_174131 6 (C 6)
      N228RootPrefix174139.prefixes6 N228RootPrefix174131.extra6
      N228RootPrefix174139.prefixes7 N228RootPrefix174131.extra7
      N228RootPrefix174139.indices6 (W 6) (W 7)
      (by decide) (by decide) (by decide)
      N228RootPrefix174139.indexed6 N228RootPrefix174131.checked6
      h6 (hE 6 (by decide))
  have h8 : HasPrefix N228RootPrefix174131.prefixes8 (W 8) :=
    union_indexed_left_174131 7 (C 7)
      N228RootPrefix174139.prefixes7 N228RootPrefix174131.extra7
      N228RootPrefix174139.prefixes8 N228RootPrefix174131.extra8
      N228RootPrefix174139.indices7 (W 7) (W 8)
      (by decide) (by decide) (by decide)
      N228RootPrefix174139.indexed7 N228RootPrefix174131.checked7
      h7 (hE 7 (by decide))
  have h9 : HasPrefix N228RootPrefix174131.prefixes9 (W 9) :=
    union_indexed_left_174131 8 (C 8)
      N228RootPrefix174139.prefixes8 N228RootPrefix174131.extra8
      N228RootPrefix174139.prefixes9 N228RootPrefix174131.extra9
      N228RootPrefix174139.indices8 (W 8) (W 9)
      (by decide) (by decide) (by decide)
      N228RootPrefix174139.indexed8 N228RootPrefix174131.checked8
      h8 (hE 8 (by decide))
  have h10 : HasPrefix N228RootPrefix174131.prefixes10 (W 10) :=
    union_indexed_left_174131 9 (C 9)
      N228RootPrefix174139.prefixes9 N228RootPrefix174131.extra9
      N228RootPrefix174139.prefixes10 N228RootPrefix174131.extra10
      N228RootPrefix174139.indices9 (W 9) (W 10)
      (by decide) (by decide) (by decide)
      N228RootPrefix174139.indexed9 N228RootPrefix174131.checked9
      h9 (hE 9 (by decide))
  have h11 : HasPrefix N228RootPrefix174131.prefixes11 (W 11) :=
    union_indexed_left_174131 10 (C 10)
      N228RootPrefix174139.prefixes10 N228RootPrefix174131.extra10
      N228RootPrefix174139.prefixes11 N228RootPrefix174131.extra11
      N228RootPrefix174139.indices10 (W 10) (W 11)
      (by decide) (by decide) (by decide)
      N228RootPrefix174139.indexed10 N228RootPrefix174131.checked10
      h10 (hE 10 (by decide))
  have h12 : HasPrefix N228RootPrefix174132.prefixes12 (W 12) := by
    rcases N228RootPrefix174131.prefix_union_cases
        N228RootPrefix174139.prefixes11 N228RootPrefix174131.extra11
        (W 11) h11 with hOld | hNew
    · exact transfer_left 11 (C 11)
        N228RootPrefix174139.prefixes11 N228RootPrefix174132.prefixes12
        (W 11) (W 12) (by decide) (by decide)
        (N228IndexedPrefixCertificate.sound (tableFrame 11)
          N228RootPrefix174132.prefixes12 N228RootPrefix174139.prefixes11
          N228RootPrefix174139.indices11 N228RootPrefix174139.indexed11)
        hOld (hE 11 (by decide))
    · exact transfer_left 11 (C 11)
        N228RootPrefix174131.extra11 N228RootPrefix174131.prefixes12
        (W 11) (W 12) (by decide) (by decide)
        N228RootPrefix174131.checked11 hNew (hE 11 (by decide))
  exact finish_twelve_174131 W C h12 hE

private theorem no_neutral_prefix174131 (W : Nat → List Nat)
    (C : Nat → Nat) (T : List Nat)
    (hroot : W 0 = [17,4,13,1] ++ T)
    (hE : ∀ t, t<23 →
      Accept (leftFrameAt t (C t)) (W t) (W (t+1))) : False := by
  have h0 : HasPrefix N228RootPrefix174131.extra0 (W 0) :=
    ⟨[17,4,13,1],by decide,T,hroot⟩
  have h1 := transfer_left 0 (C 0)
    N228RootPrefix174131.extra0 N228RootPrefix174131.prefixes1
    (W 0) (W 1) (by decide) (by decide)
    N228RootPrefix174131.checked0 h0 (hE 0 (by decide))
  exact finish_from_one_174131 W C h1 hE

private theorem no_neutral_prefix1741310 (W : Nat → List Nat)
    (C : Nat → Nat) (T : List Nat)
    (hroot : W 0 = [17,4,13,10] ++ T)
    (hE : ∀ t, t<23 →
      Accept (leftFrameAt t (C t)) (W t) (W (t+1))) : False := by
  have h0 : HasPrefix N228RootPrefix1741310.prefixes0 (W 0) :=
    ⟨[17,4,13,10],by decide,T,hroot⟩
  have h1 := transfer_left 0 (C 0)
    N228RootPrefix1741310.prefixes0 N228RootPrefix174131.extra1
    (W 0) (W 1) (by decide) (by decide)
    N228RootPrefix1741310.checked0 h0 (hE 0 (by decide))
  apply finish_from_one_174131 W C _ hE
  exact N228RootPrefix174131.prefix_union_right
    N228RootPrefix174139.prefixes1 N228RootPrefix174131.extra1 (W 1) h1

/-- Each independent actual neutral LEFT root excludes this four-cell
prefix with arbitrary finite tail and the stream's true carries. -/
theorem leftCaps228_no_prefix174131 (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (T : List Nat) :
    P (76*k.val) ≠ [17,4,13,1] ++ T := by
  intro hroot
  apply no_neutral_prefix174131 (lapWord P k) (lapCarry P k) (T++[9,9])
  · simpa only [lapWord,Nat.add_zero,List.append_assoc] using
      congrArg (fun Q => Q++[9,9]) hroot
  · intro t ht
    exact lap_accept P hL k t (by omega)

/-- The same opening-only transport for fourth coefficient10.
No closing-border bound is imported. -/
theorem leftCaps228_no_prefix1741310 (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (T : List Nat) :
    P (76*k.val) ≠ [17,4,13,10] ++ T := by
  intro hroot
  apply no_neutral_prefix1741310 (lapWord P k) (lapCarry P k) (T++[9,9])
  · simpa only [lapWord,Nat.add_zero,List.append_assoc] using
      congrArg (fun Q => Q++[9,9]) hroot
  · intro t ht
    exact lap_accept P hL k t (by omega)

#print axioms leftCaps228_no_prefix174131
#print axioms leftCaps228_no_prefix1741310
end NeutralNineLeftOpening
