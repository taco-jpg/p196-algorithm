import P196.N228RootPrefix1730.Phase00
import P196.N228RootPrefix1730.Phase04
import P196.N228RootPrefix1730.Phase08
import P196.N228RootPrefix1730.Phase12
import P196.NeutralNineLeftCharge.Data

/-!
This consumer reuses the existing N228RootPrefix1730 and
N228RootPrefix17307 finite certificates on the actual neutral LEFT frame.
The private checker equality is the identical definitional proof already
checked in SpatialLeft13Head.Opening and SpatialLeft13Prefix.Prefix17307.
No finite prefix relation is enumerated again.

The actual high inlet is 1 minus the transmitted low carry. Full synthetic
Accept, its physical prefix guard, and the target crop remain premises.
The three lap roots retain independent words and independent carries.
-/
namespace NeutralNineLeftPrefix1730
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

-- Exact private reuse of d13's checked six-field definitional adapter.
private theorem stepCheck_leftFrame (f : Frame) (cR lowB highB vFirst : Nat)
    (S D : List (List Nat)) :
    stepCheck (PeriodicCapGluing.leftFrame f cR lowB highB vFirst) S D =
      stepCheck f S D := rfl

private theorem transfer_left (t c : Nat) (S D : List (List Nat)) (Q Z : List Nat)
    (geom : RenewalPrefixBarrier.Geometry (tableFrame (t%76)))
    (lens : S.all (fun U => decide
      ((tableFrame (t%76)).targetLeft.length ≤ U.length)) = true)
    (cert : stepCheck (tableFrame (t%76)) S D = true)
    (hp : HasPrefix S Q) (hE : Accept (leftFrameAt t c) Q Z) :
    HasPrefix D Z := by
  have hg : RenewalPrefixBarrier.Geometry (leftFrameAt t c) := by
    rcases geom with ⟨_,_,h00,_,h10,_,ht⟩
    simp only [RenewalPrefixBarrier.Geometry, leftFrameAt,
      PeriodicCapGluing.leftFrame, List.length_cons, List.length_nil,
      List.length_replicate]
    exact ⟨True.intro,True.intro,h00,h00,h10,h10,ht⟩
  have hi : (leftFrameAt t c).highIn ≤ 1 := by
    change 1-c ≤ 1
    omega
  apply transfer (leftFrameAt t c) S D Q Z hg hi lens ?_ hp hE
  simpa only [leftFrameAt,stepCheck_leftFrame] using cert

private theorem finish_seven (W : Nat → List Nat) (C : Nat → Nat)
    (h16 : HasPrefix N228RootPrefix17307.prefixes16 (W 16))
    (hE : ∀ t, t<23 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) :
    False := by
  have h17 := transfer_left 16 (C 16) N228RootPrefix17307.prefixes16
    N228RootPrefix17307.prefixes17 (W 16) (W 17) (by decide) (by decide)
    N228RootPrefix17307.check16 h16 (hE 16 (by decide))
  have h18 := transfer_left 17 (C 17) N228RootPrefix17307.prefixes17
    N228RootPrefix17307.prefixes18 (W 17) (W 18) (by decide) (by decide)
    N228RootPrefix17307.check17 h17 (hE 17 (by decide))
  have h19 := transfer_left 18 (C 18) N228RootPrefix17307.prefixes18
    N228RootPrefix17307.prefixes19 (W 18) (W 19) (by decide) (by decide)
    N228RootPrefix17307.check18 h18 (hE 18 (by decide))
  have h20 := transfer_left 19 (C 19) N228RootPrefix17307.prefixes19
    N228RootPrefix17307.prefixes20 (W 19) (W 20) (by decide) (by decide)
    N228RootPrefix17307.check19 h19 (hE 19 (by decide))
  have h21 := transfer_left 20 (C 20) N228RootPrefix17307.prefixes20
    N228RootPrefix17307.prefixes21 (W 20) (W 21) (by decide) (by decide)
    N228RootPrefix17307.check20 h20 (hE 20 (by decide))
  have h22 := transfer_left 21 (C 21) N228RootPrefix17307.prefixes21
    N228RootPrefix17307.prefixes22 (W 21) (W 22) (by decide) (by decide)
    N228RootPrefix17307.check21 h21 (hE 21 (by decide))
  have h23 := transfer_left 22 (C 22) N228RootPrefix17307.prefixes22
    N228RootPrefix17307.prefixes23 (W 22) (W 23) (by decide) (by decide)
    N228RootPrefix17307.check22 h22 (hE 22 (by decide))
  obtain ⟨U,hU,_,_⟩ := h23
  exact List.not_mem_nil hU

private theorem no_seven (W : Nat → List Nat) (C : Nat → Nat) (T : List Nat)
    (hroot : W 0 = [17,3,0,7] ++ T)
    (hE : ∀ t, t<23 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) :
    False := by
  have h0 : HasPrefix N228RootPrefix17307.prefixes0 (W 0) :=
    ⟨[17,3,0,7],by decide,T,hroot⟩
  have h1 := transfer_left 0 (C 0) N228RootPrefix17307.prefixes0
    N228RootPrefix17307.prefixes1 (W 0) (W 1) (by decide) (by decide)
    N228RootPrefix17307.check0 h0 (hE 0 (by decide))
  have h2 := transfer_left 1 (C 1) N228RootPrefix17307.prefixes1
    N228RootPrefix17307.prefixes2 (W 1) (W 2) (by decide) (by decide)
    N228RootPrefix17307.check1 h1 (hE 1 (by decide))
  have h3 := transfer_left 2 (C 2) N228RootPrefix17307.prefixes2
    N228RootPrefix17307.prefixes3 (W 2) (W 3) (by decide) (by decide)
    N228RootPrefix17307.check2 h2 (hE 2 (by decide))
  have h4 := transfer_left 3 (C 3) N228RootPrefix17307.prefixes3
    N228RootPrefix17307.prefixes4 (W 3) (W 4) (by decide) (by decide)
    N228RootPrefix17307.check3 h3 (hE 3 (by decide))
  have h5 := transfer_left 4 (C 4) N228RootPrefix17307.prefixes4
    N228RootPrefix17307.prefixes5 (W 4) (W 5) (by decide) (by decide)
    N228RootPrefix17307.check4 h4 (hE 4 (by decide))
  have h6 := transfer_left 5 (C 5) N228RootPrefix17307.prefixes5
    N228RootPrefix17307.prefixes6 (W 5) (W 6) (by decide) (by decide)
    N228RootPrefix17307.check5 h5 (hE 5 (by decide))
  have h7 := transfer_left 6 (C 6) N228RootPrefix17307.prefixes6
    N228RootPrefix17307.prefixes7 (W 6) (W 7) (by decide) (by decide)
    N228RootPrefix17307.check6 h6 (hE 6 (by decide))
  have h8 := transfer_left 7 (C 7) N228RootPrefix17307.prefixes7
    N228RootPrefix17307.prefixes8 (W 7) (W 8) (by decide) (by decide)
    N228RootPrefix17307.check7 h7 (hE 7 (by decide))
  have h9 := transfer_left 8 (C 8) N228RootPrefix17307.prefixes8
    N228RootPrefix17307.prefixes9 (W 8) (W 9) (by decide) (by decide)
    N228RootPrefix17307.check8 h8 (hE 8 (by decide))
  have h10 := transfer_left 9 (C 9) N228RootPrefix17307.prefixes9
    N228RootPrefix17307.prefixes10 (W 9) (W 10) (by decide) (by decide)
    N228RootPrefix17307.check9 h9 (hE 9 (by decide))
  have h11 := transfer_left 10 (C 10) N228RootPrefix17307.prefixes10
    N228RootPrefix17307.prefixes11 (W 10) (W 11) (by decide) (by decide)
    N228RootPrefix17307.check10 h10 (hE 10 (by decide))
  have h12 := transfer_left 11 (C 11) N228RootPrefix17307.prefixes11
    N228RootPrefix17307.prefixes12 (W 11) (W 12) (by decide) (by decide)
    N228RootPrefix17307.check11 h11 (hE 11 (by decide))
  have h13 := transfer_left 12 (C 12) N228RootPrefix17307.prefixes12
    N228RootPrefix17307.prefixes13 (W 12) (W 13) (by decide) (by decide)
    N228RootPrefix17307.check12 h12 (hE 12 (by decide))
  have h14 := transfer_left 13 (C 13) N228RootPrefix17307.prefixes13
    N228RootPrefix17307.prefixes14 (W 13) (W 14) (by decide) (by decide)
    N228RootPrefix17307.check13 h13 (hE 13 (by decide))
  have h15 := transfer_left 14 (C 14) N228RootPrefix17307.prefixes14
    N228RootPrefix17307.prefixes15 (W 14) (W 15) (by decide) (by decide)
    N228RootPrefix17307.check14 h14 (hE 14 (by decide))
  have h16 := transfer_left 15 (C 15) N228RootPrefix17307.prefixes15
    N228RootPrefix17307.prefixes16 (W 15) (W 16) (by decide) (by decide)
    N228RootPrefix17307.check15 h15 (hE 15 (by decide))
  exact finish_seven W C h16 hE

private theorem no_other_fourth (W : Nat → List Nat) (C : Nat → Nat)
    (c : Nat) (T : List Nat) (hc : c≤18) (hne : c≠7)
    (hroot : W 0 = [17,3,0,c] ++ T)
    (hE : ∀ t, t<23 → Accept (leftFrameAt t (C t)) (W t) (W (t+1))) :
    False := by
  have h0 : HasPrefix N228RootPrefix1730.prefixes0 (W 0) :=
    ⟨[17,3,0,c],N228RootPrefix1730.initial_member c hc hne,T,hroot⟩
  have h1 := transfer_left 0 (C 0) N228RootPrefix1730.prefixes0
    N228RootPrefix1730.prefixes1 (W 0) (W 1) (by decide) (by decide)
    N228RootPrefix1730.check0 h0 (hE 0 (by decide))
  have h2 := transfer_left 1 (C 1) N228RootPrefix1730.prefixes1
    N228RootPrefix1730.prefixes2 (W 1) (W 2) (by decide) (by decide)
    N228RootPrefix1730.check1 h1 (hE 1 (by decide))
  have h3 := transfer_left 2 (C 2) N228RootPrefix1730.prefixes2
    N228RootPrefix1730.prefixes3 (W 2) (W 3) (by decide) (by decide)
    N228RootPrefix1730.check2 h2 (hE 2 (by decide))
  have h4 := transfer_left 3 (C 3) N228RootPrefix1730.prefixes3
    N228RootPrefix1730.prefixes4 (W 3) (W 4) (by decide) (by decide)
    N228RootPrefix1730.check3 h3 (hE 3 (by decide))
  have h5 := transfer_left 4 (C 4) N228RootPrefix1730.prefixes4
    N228RootPrefix1730.prefixes5 (W 4) (W 5) (by decide) (by decide)
    N228RootPrefix1730.check4 h4 (hE 4 (by decide))
  have h6 := transfer_left 5 (C 5) N228RootPrefix1730.prefixes5
    N228RootPrefix1730.prefixes6 (W 5) (W 6) (by decide) (by decide)
    N228RootPrefix1730.check5 h5 (hE 5 (by decide))
  have h7 := transfer_left 6 (C 6) N228RootPrefix1730.prefixes6
    N228RootPrefix1730.prefixes7 (W 6) (W 7) (by decide) (by decide)
    N228RootPrefix1730.check6 h6 (hE 6 (by decide))
  have h8 := transfer_left 7 (C 7) N228RootPrefix1730.prefixes7
    N228RootPrefix1730.prefixes8 (W 7) (W 8) (by decide) (by decide)
    N228RootPrefix1730.check7 h7 (hE 7 (by decide))
  have h9 := transfer_left 8 (C 8) N228RootPrefix1730.prefixes8
    N228RootPrefix1730.prefixes9 (W 8) (W 9) (by decide) (by decide)
    N228RootPrefix1730.check8 h8 (hE 8 (by decide))
  have h10 := transfer_left 9 (C 9) N228RootPrefix1730.prefixes9
    N228RootPrefix1730.prefixes10 (W 9) (W 10) (by decide) (by decide)
    N228RootPrefix1730.check9 h9 (hE 9 (by decide))
  have h11 := transfer_left 10 (C 10) N228RootPrefix1730.prefixes10
    N228RootPrefix1730.prefixes11 (W 10) (W 11) (by decide) (by decide)
    N228RootPrefix1730.check10 h10 (hE 10 (by decide))
  have h12 := transfer_left 11 (C 11) N228RootPrefix1730.prefixes11
    N228RootPrefix1730.prefixes12 (W 11) (W 12) (by decide) (by decide)
    N228RootPrefix1730.check11 h11 (hE 11 (by decide))
  have h13 := transfer_left 12 (C 12) N228RootPrefix1730.prefixes12
    N228RootPrefix1730.prefixes13 (W 12) (W 13) (by decide) (by decide)
    N228RootPrefix1730.check12 h12 (hE 12 (by decide))
  have h14 := transfer_left 13 (C 13) N228RootPrefix1730.prefixes13
    N228RootPrefix1730.prefixes14 (W 13) (W 14) (by decide) (by decide)
    N228RootPrefix1730.check13 h13 (hE 13 (by decide))
  have h15 := transfer_left 14 (C 14) N228RootPrefix1730.prefixes14
    N228RootPrefix1730.prefixes15 (W 14) (W 15) (by decide) (by decide)
    N228RootPrefix1730.check14 h14 (hE 14 (by decide))
  have h16 := transfer_left 15 (C 15) N228RootPrefix1730.prefixes15
    N228RootPrefix1730.prefixes16 (W 15) (W 16) (by decide) (by decide)
    N228RootPrefix1730.check15 h15 (hE 15 (by decide))
  rw [N228RootPrefix1730.prefixes16_eq_old] at h16
  exact finish_seven W C h16 hE

/-- Every actual neutral LEFT stream avoids the free-cap prefix1730 at
each independent lap root. No cap width, RIGHT acceptance, constant carry,
or equality between the three laps is assumed. -/
theorem leftCaps228_no_prefix1730 (P : Nat → List Nat) (hL : LeftCaps228 P)
    (k : Fin 3) (T : List Nat) : P (76*k.val) ≠ [17,3,0] ++ T := by
  intro hroot
  let W : Nat → List Nat := fun i => P (76*k.val+i) ++ [9,9]
  let C : Nat → Nat := fun i => leftCarry (P (76*k.val+i)) (76*k.val+i)
  have hE : ∀ i, i<23 → Accept (leftFrameAt i (C i)) (W i) (W (i+1)) := by
    intro i hi
    have hk := k.isLt
    have ht : 76*k.val+i < 228 := by omega
    have hn : 76*k.val+i+1 < 228 := by omega
    have hm : (76*k.val+i)%76 = i%76 := by omega
    have he := hL (76*k.val+i) ht
    rw [Nat.mod_eq_of_lt hn] at he
    simpa only [W,C,leftFrameAt,hm,Nat.add_assoc] using he
  cases T with
  | nil =>
      -- Padding supplies the fourth coefficient9; the original RIGHT-border
      -- short-word argument is neither assumed nor reused.
      have hr : W 0 = [17,3,0,9] ++ [9] := by
        simpa only [W,Nat.add_zero,List.append_nil] using
          congrArg (fun Q => Q ++ [9,9]) hroot
      exact no_other_fourth W C 9 [9] (by decide) (by decide) hr hE
  | cons c T =>
      have hr : W 0 = [17,3,0,c] ++ (T ++ [9,9]) := by
        simpa only [W,Nat.add_zero,List.append_assoc,List.cons_append] using
          congrArg (fun Q => Q ++ [9,9]) hroot
      have hc : c≤18 := (hE 0 (by decide)).1 c (by rw [hr]; simp)
      by_cases h7 : c=7
      · subst c
        exact no_seven W C (T ++ [9,9]) hr hE
      · exact no_other_fourth W C c (T ++ [9,9]) hc h7 hr hE

/-- Direct constructor interface for the first three free coefficients.
The source word remains the free cap, rather than its padded extension. -/
theorem leftCaps228_take3_ne_prefix1730 (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) : (P (76*k.val)).take 3 ≠ [17,3,0] := by
  intro he
  apply leftCaps228_no_prefix1730 P hL k ((P (76*k.val)).drop 3)
  simpa only [he] using (List.take_append_drop 3 (P (76*k.val))).symm

#print axioms leftCaps228_no_prefix1730
#print axioms leftCaps228_take3_ne_prefix1730
end NeutralNineLeftPrefix1730

