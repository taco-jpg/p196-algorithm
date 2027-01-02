import P196.OriginalMotifCarryCoefficient

/-!
Complete long-cap preserving-nine edge family.
The prefix and motif loop follow qualified NineLocalSignFlip; the suffix is
10,0 and an arbitrary zero loop. Full carry-probe arithmetic is still pending.
SOURCE_ONLY_UNCOMPILED. No returned path or actual196 entry is asserted.
-/
namespace P196.OriginalMotifNineLongCapProbe
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue P196.OriginalMotifCarryCoefficient
set_option autoImplicit false
set_option Elab.async false

private def port : State := ⟨0,0,1,-1,true⟩
private def middle : State := ⟨0,1,0,-1,true⟩
private def finish : State := ⟨0,0,0,-1,true⟩

private theorem zeros_path (n : Nat) :
    PairPath finish (motifPower [0] n) (motifPower [0] n) finish := by
  have h0 : Transition finish 0 finish := by decide
  have he0 : emit finish 0 finish.high = 0 := by decide
  induction n with
  | zero => exact PairPath.nil finish
  | succ n ih =>
      simpa only [motifPower, List.cons_append, List.nil_append, he0] using
        PairPath.cons h0 ih

private def input (n : Nat) : Frame :=
  ⟨[4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩
private def output (n : Nat) : Frame :=
  ⟨[9], [9], 0 :: 1 :: motifPower [0] n, some 0⟩

private def edge (n : Nat) : MotifEdge (input n) (output n) := by
  have h4 : Transition (initial 0) 4 port := by decide
  have h9 : Transition port 9 port := by decide
  have h10 : Transition port 10 middle := by decide
  have h0 : Transition middle 0 finish := by decide
  have he4 : emit (initial 0) 4 port.high = 9 := by decide
  have he9 : emit port 9 port.high = 9 := by decide
  have he10 : emit port 10 middle.high = 0 := by decide
  have he0 : emit middle 0 finish.high = 1 := by decide
  have hp : PairPath (initial 0) [4] [9] port := by
    simpa only [he4] using PairPath.cons h4 (PairPath.nil port)
  have hl : PairPath port [9] [9] port := by
    simpa only [he9] using PairPath.cons h9 (PairPath.nil port)
  have hs : PairPath port (10 :: 0 :: motifPower [0] n)
      (0 :: 1 :: motifPower [0] n) finish := by
    simpa only [he10, he0] using
      PairPath.cons h10 (PairPath.cons h0 (zeros_path n))
  exact {
    overflow := 0
    port := port
    finish := finish
    outLeft := [9]
    outMotif := [9]
    outRight := 0 :: 1 :: motifPower [0] n
    bridge := []
    added := 0
    leftAdded := 0
    rightAdded := 0
    added_split := rfl
    start_valid := by decide
    prefixPath := hp
    loop := hl
    suffix := hs
    terminal := by
      change Terminal finish (some 0)
      decide
    left_layout := rfl
    bridge_layout := rfl
    right_layout := rfl
    center_layout := rfl
  }

theorem nine_fixed_prefix_long_cap_edges (n : Nat) :
    ∃ (e : MotifEdge
      (⟨[4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩ : Frame)
      (⟨[9], [9], 0 :: 1 :: motifPower [0] n, some 0⟩ : Frame)),
      e.overflow = 0 ∧ e.port = (⟨0,0,1,-1,true⟩ : State) ∧
      e.finish = (⟨0,0,0,-1,true⟩ : State) ∧
      e.outLeft = [9] ∧ e.outMotif = [9] ∧
      e.outRight = 0 :: 1 :: motifPower [0] n ∧
      e.bridge = [] ∧ e.added = 0 ∧ e.leftAdded = 0 ∧ e.rightAdded = 0 ∧
      ∀ k : Nat,
        Ready ((⟨[4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩ : Frame).word k) ∧
        stepWord ((⟨[4], [9], 10 :: 0 :: motifPower [0] n, some 0⟩ : Frame).word k) =
          ((⟨[9], [9], 0 :: 1 :: motifPower [0] n, some 0⟩ : Frame).word k) := by
  refine ⟨edge n, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro k
  simpa only [show (edge n).added = 0 from rfl, Nat.add_zero] using
    motif_edge_sound (edge n) k

#print axioms P196.OriginalMotifNineLongCapProbe.nine_fixed_prefix_long_cap_edges
end P196.OriginalMotifNineLongCapProbe
