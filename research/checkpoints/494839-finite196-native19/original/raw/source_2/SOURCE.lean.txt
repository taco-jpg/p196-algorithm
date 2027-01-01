import P196.OriginalMotifZeroDefectEntry

/-!
Exact fixed-boundary termination of the supplied actual196 zero-defect example.
The original full left caps, motifs, empty right caps, true centers, and ports
are retained. This excludes only these exact outgoing MotifEdge obligations;
it does not exclude other Frame representations or prove a Lychrel result.

The private lowCarry/path_low adapters are token-renamed copies of
endCarry/path_end in OriginalMotifZeroRightEdge c15a170668bdb624e5e2572a1e0418f15d8fde2c.
Their exact defining bodies are also present in the reviewed Probe705117 source.
No private imported declaration is called. The only direct import is the
qualified actual145 OriginalMotifZeroDefectEntry063916 module.
Finite transition facts use ordinary kernel decide; no native evaluator.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifZeroScalarEscape

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifZeroDefectEntry
open P196.OriginalArithmeticGuard (V)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private def lowCarry : Nat → List Nat → Nat
  | c, [] => c
  | c, q :: xs => lowCarry ((q + c) / 10) xs

private theorem path_low {s t : State} {xs ys : List Nat}
    (h : PairPath s xs ys t) :
    lowCarry s.low xs = t.low := by
  induction h with
  | nil s => rfl
  | @cons s t u q xs ys he ht ih =>
      have hl : t.low = (q + s.low) / 10 := by
        rw [he.2.2.2.2]
        rfl
      change lowCarry ((q + s.low) / 10) xs = u.low
      rw [← hl]
      exact ih

/-- The exact left boundary forces low carry one, which the motif eight
cannot preserve in an original closed loop. -/
theorem eight_boundary_no_outgoing :
    ∀ b : Frame, ¬ Nonempty (MotifEdge
      (⟨[17,9,9,10,9], [8], [], none⟩ : Frame) b) := by
  intro b ⟨e⟩
  have hp := path_low e.prefixPath
  change 1 = e.port.low at hp
  have hl := path_low e.loop
  change (8 + e.port.low) / 10 = e.port.low at hl
  rw [← hp] at hl
  have hzero : (0 : Nat) = 1 := hl
  cases hzero

/-- Removing the final four from the left cap changes the fixed loop
boundary: the resulting low carry one cannot close a motif-four loop. -/
theorem shortened_four_boundary_no_outgoing :
    ∀ b : Frame, ¬ Nonempty (MotifEdge
      (⟨[8,9,9,15], [4], [], none⟩ : Frame) b) := by
  intro b ⟨e⟩
  have hp := path_low e.prefixPath
  change 1 = e.port.low at hp
  have hl := path_low e.loop
  change (4 + e.port.low) / 10 = e.port.low at hl
  rw [← hp] at hl
  have hzero : (0 : Nat) = 1 := hl
  cases hzero

private def state00 : State := ⟨0,0,0,-1,true⟩
private def state01 : State := ⟨0,0,1,-1,true⟩
private def state10 : State := ⟨0,1,0,-1,true⟩

/-- A complete second original edge, with zero overflow and zero copy gain. -/
def secondEdge : MotifEdge
    (⟨[8,9,9,15,4], [4], [], none⟩ : Frame)
    (⟨[17,9,9,10,9], [8], [], none⟩ : Frame) := by
  have h8 : Transition (initial 0) 8 state01 := by decide
  have h9 : Transition state01 9 state01 := by decide
  have h15 : Transition state01 15 state10 := by decide
  have h4 : Transition state10 4 state00 := by decide
  have hloop : Transition state00 4 state00 := by decide
  have e8 : emit (initial 0) 8 state01.high = 17 := by decide
  have e9 : emit state01 9 state01.high = 9 := by decide
  have e15 : emit state01 15 state10.high = 10 := by decide
  have e4 : emit state10 4 state00.high = 9 := by decide
  have eLoop : emit state00 4 state00.high = 8 := by decide
  have hpRaw := PairPath.cons h8 (PairPath.cons h9
    (PairPath.cons h9 (PairPath.cons h15
      (PairPath.cons h4 (PairPath.nil state00)))))
  have hp : PairPath (initial 0) [8,9,9,15,4] [17,9,9,10,9] state00 := by
    simpa only [e8,e9,e15,e4] using hpRaw
  have hl : PairPath state00 [4] [8] state00 := by
    simpa only [eLoop] using PairPath.cons hloop (PairPath.nil state00)
  exact {
    overflow := 0
    port := state00
    finish := state00
    outLeft := [17,9,9,10,9]
    outMotif := [8]
    outRight := []
    bridge := []
    added := 0
    leftAdded := 0
    rightAdded := 0
    added_split := rfl
    start_valid := by decide
    prefixPath := hp
    loop := hl
    suffix := PairPath.nil state00
    terminal := by decide
    left_layout := rfl
    bridge_layout := rfl
    right_layout := rfl
    center_layout := rfl
  }

/-- All exponents retain the complete original word and its exact next word. -/
theorem second_edge_sound (k : Nat) :
    Ready ((⟨[8,9,9,15,4], [4], [], none⟩ : Frame).word k) ∧
    stepWord ((⟨[8,9,9,15,4], [4], [], none⟩ : Frame).word k) = (⟨[17,9,9,10,9], [8], [], none⟩ : Frame).word k := by
  have hs := motif_edge_sound secondEdge k
  simpa only [show secondEdge.added = 0 from rfl, Nat.add_zero] using hs

/-- The qualified actual196 entry reaches the exact motif-eight dead end after
two original steps at every exponent. The literal entry is at exponent zero;
alternative Frame decompositions and later arbitrary dynamics remain open. -/
theorem actual196_two_step_fixed_boundary_dead_end :
    ∃ d : Nat → Nat,
      Canonical (Lychrel196.orbit 196 21) d 12 ∧
      foldPrefix 12 (columnSum d 12) = (⟨[4,4,9,17,11], [11], [], none⟩ : Frame).word 0 ∧
      V ((⟨[4,4,9,17,11], [11], [], none⟩ : Frame).word 0) = Lychrel196.orbit 196 22 ∧
      V ((⟨[4,4,9,17,11], [11], [], none⟩ : Frame).word 0) = 450822227944 ∧
      (∀ k : Nat,
        Ready ((⟨[4,4,9,17,11], [11], [], none⟩ : Frame).word k) ∧
        ¬ FiniteBad ((⟨[4,4,9,17,11], [11], [], none⟩ : Frame).word k) ∧
        ¬ FiniteBad ((⟨[8,9,9,15,4], [4], [], none⟩ : Frame).word k) ∧
        stepWord ((⟨[4,4,9,17,11], [11], [], none⟩ : Frame).word k) = (⟨[8,9,9,15,4], [4], [], none⟩ : Frame).word k ∧
        stepWord (stepWord ((⟨[4,4,9,17,11], [11], [], none⟩ : Frame).word k)) = (⟨[17,9,9,10,9], [8], [], none⟩ : Frame).word k) ∧
      ∀ b : Frame, ¬ Nonempty (MotifEdge (⟨[17,9,9,10,9], [8], [], none⟩ : Frame) b) := by
  obtain ⟨a, b, e, d, ha, hb, hcanonical, hfold, hvalue, hnumber,
    _, _, _, _, _, _, hsem⟩ := actual196_zero_defect_outgoing_edge
  refine ⟨d, hcanonical, ?_, ?_, ?_, ?_, eight_boundary_no_outgoing⟩
  · simpa only [ha] using hfold
  · simpa only [ha] using hvalue
  · simpa only [ha] using hnumber
  · intro k
    have hk := hsem k
    have hfirst : stepWord ((⟨[4,4,9,17,11], [11], [], none⟩ : Frame).word k) = (⟨[8,9,9,15,4], [4], [], none⟩ : Frame).word k := by
      simpa only [ha, hb] using hk.2.2.1
    refine ⟨?_, ?_, ?_, hfirst, ?_⟩
    · simpa only [ha] using hk.1
    · simpa only [ha] using hk.2.1
    · simpa only [hb] using hk.2.2.2
    · rw [hfirst]
      exact (second_edge_sound k).2

#print axioms P196.OriginalMotifZeroScalarEscape.eight_boundary_no_outgoing
#print axioms P196.OriginalMotifZeroScalarEscape.shortened_four_boundary_no_outgoing
#print axioms P196.OriginalMotifZeroScalarEscape.secondEdge
#print axioms P196.OriginalMotifZeroScalarEscape.second_edge_sound
#print axioms P196.OriginalMotifZeroScalarEscape.actual196_two_step_fixed_boundary_dead_end

end P196.OriginalMotifZeroScalarEscape
