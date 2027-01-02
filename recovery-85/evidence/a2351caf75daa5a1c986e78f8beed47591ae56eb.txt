import P196.OriginalMotifNineLongCapProbe

/-!
Exact continuation of the admitted long-cap amplification family.
The first new flat clock still preserves nine; the next flat clock emits
eighteen throughout the pumped interval and has no nine in either cap.
The two-clock and four-clock word conclusions retain the true complete
original update. Any competing MotifEdge chain must satisfy those same
word updates, so its final motif cannot contain nine.

The four state/zero-path adapters are literal qualified LongCap reuse.
SOURCE_ONLY_UNCOMPILED. No finite computation is used as an all-size proof.
-/
namespace P196.OriginalMotifNineLongCapEscape

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifNineLongCapProbe

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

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

private def third (n : Nat) : Frame :=
  ⟨[3,2], [9], 10 :: 1 :: 1 :: motifPower [0] n, none⟩

private def fourth (n : Nat) : Frame :=
  ⟨[6,5], [9], 0 :: 3 :: 2 :: motifPower [0] n, none⟩

private def escaped (n : Nat) : Frame :=
  ⟨[12,10], [18], 0 :: 6 :: 4 :: motifPower [0] n, none⟩

private def thirdEdge (n : Nat) : MotifEdge (third n) (fourth n) := by
  have h3 : Transition (initial 0) 3 finish := by decide
  have h2 : Transition finish 2 port := by decide
  have h9 : Transition port 9 port := by decide
  have h10 : Transition port 10 middle := by decide
  have h1m : Transition middle 1 finish := by decide
  have h1 : Transition finish 1 finish := by decide
  have he3 : emit (initial 0) 3 finish.high = 6 := by decide
  have he2 : emit finish 2 port.high = 5 := by decide
  have he9 : emit port 9 port.high = 9 := by decide
  have he10 : emit port 10 middle.high = 0 := by decide
  have he1m : emit middle 1 finish.high = 3 := by decide
  have he1 : emit finish 1 finish.high = 2 := by decide
  have hp : PairPath (initial 0) [3,2] [6,5] port := by
    simpa only [he3, he2] using
      PairPath.cons h3 (PairPath.cons h2 (PairPath.nil port))
  have hl : PairPath port [9] [9] port := by
    simpa only [he9] using PairPath.cons h9 (PairPath.nil port)
  have hs : PairPath port (10 :: 1 :: 1 :: motifPower [0] n)
      (0 :: 3 :: 2 :: motifPower [0] n) finish := by
    simpa only [he10, he1m, he1] using
      PairPath.cons h10
        (PairPath.cons h1m (PairPath.cons h1 (zeros_path n)))
  exact {
    overflow := 0
    port := port
    finish := finish
    outLeft := [6,5]
    outMotif := [9]
    outRight := 0 :: 3 :: 2 :: motifPower [0] n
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
      change Terminal finish none
      decide
    left_layout := rfl
    bridge_layout := rfl
    right_layout := by
      change (0 :: 3 :: 2 :: motifPower [0] n) ++ [] =
        0 :: 3 :: 2 :: motifPower [0] n
      simp only [List.append_nil]
    center_layout := rfl
  }

private def fourthEdge (n : Nat) : MotifEdge (fourth n) (escaped n) := by
  have h6 : Transition (initial 0) 6 finish := by decide
  have h5 : Transition finish 5 finish := by decide
  have h9 : Transition finish 9 finish := by decide
  have h0 : Transition finish 0 finish := by decide
  have h3 : Transition finish 3 finish := by decide
  have h2 : Transition finish 2 finish := by decide
  have he6 : emit (initial 0) 6 finish.high = 12 := by decide
  have he5 : emit finish 5 finish.high = 10 := by decide
  have he9 : emit finish 9 finish.high = 18 := by decide
  have he0 : emit finish 0 finish.high = 0 := by decide
  have he3 : emit finish 3 finish.high = 6 := by decide
  have he2 : emit finish 2 finish.high = 4 := by decide
  have hp : PairPath (initial 0) [6,5] [12,10] finish := by
    simpa only [he6, he5] using
      PairPath.cons h6 (PairPath.cons h5 (PairPath.nil finish))
  have hl : PairPath finish [9] [18] finish := by
    simpa only [he9] using PairPath.cons h9 (PairPath.nil finish)
  have hs : PairPath finish (0 :: 3 :: 2 :: motifPower [0] n)
      (0 :: 6 :: 4 :: motifPower [0] n) finish := by
    simpa only [he0, he3, he2] using
      PairPath.cons h0
        (PairPath.cons h3 (PairPath.cons h2 (zeros_path n)))
  exact {
    overflow := 0
    port := finish
    finish := finish
    outLeft := [12,10]
    outMotif := [18]
    outRight := 0 :: 6 :: 4 :: motifPower [0] n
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
      change Terminal finish none
      decide
    left_layout := rfl
    bridge_layout := rfl
    right_layout := by
      change (0 :: 6 :: 4 :: motifPower [0] n) ++ [] =
        0 :: 6 :: 4 :: motifPower [0] n
      simp only [List.append_nil]
    center_layout := rfl
  }

private theorem absent_power (q : Nat) (B : List Nat)
    (h : q ∉ B) (n : Nat) : q ∉ motifPower B n := by
  induction n with
  | zero =>
    intro hm
    cases hm
  | succ n ih =>
    intro hm
    change q ∈ B ++ motifPower B n at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact h hm
    · exact ih hm

private theorem escaped_no_nine (n k : Nat) :
    9 ∉ ((escaped n).word k).pairs := by
  have hp : 9 ∉ motifPower [18] (k + 1) :=
    absent_power 9 [18] (by decide) (k + 1)
  have hz : 9 ∉ motifPower [0] n :=
    absent_power 9 [0] (by decide) n
  intro hm
  change 9 ∈ ([12,10] ++ motifPower [18] (k + 1)) ++
    (0 :: 6 :: 4 :: motifPower [0] n) at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · exact (by decide : (9 : Nat) ∉ [12,10]) hm
    · exact hp hm
  · rcases List.mem_cons.mp hm with hm | hm
    · omega
    · rcases List.mem_cons.mp hm with hm | hm
      · omega
      · rcases List.mem_cons.mp hm with hm | hm
        · omega
        · exact hz hm

private theorem motif_mem_word (a : Frame) (k q : Nat)
    (hq : q ∈ a.motif) : q ∈ (a.word k).pairs := by
  change q ∈ (a.left ++ motifPower a.motif (k + 1)) ++ a.right
  apply List.mem_append.mpr
  apply Or.inl
  apply List.mem_append.mpr
  apply Or.inr
  change q ∈ a.motif ++ motifPower a.motif k
  exact List.mem_append.mpr (Or.inl hq)

theorem long_cap_two_step_no_nine (n k : Nat) :
    9 ∉ (stepWord (stepWord
      ((⟨[3,2], [9], 10 :: 1 :: 1 :: motifPower [0] n, none⟩ : Frame).word k))).pairs := by
  have h0 := (motif_edge_sound (thirdEdge n) k).2
  have h1 := (motif_edge_sound (fourthEdge n) k).2
  change stepWord ((third n).word k) = (fourth n).word (k + 0) at h0
  change stepWord ((fourth n).word k) = (escaped n).word (k + 0) at h1
  simp only [Nat.add_zero] at h0 h1
  change 9 ∉ (stepWord (stepWord ((third n).word k))).pairs
  rw [h0, h1]
  exact escaped_no_nine n k

theorem long_cap_two_edges_lose_nine (n : Nat) {b c : Frame}
    (e0 : MotifEdge
      (⟨[3,2], [9], 10 :: 1 :: 1 :: motifPower [0] n, none⟩ : Frame) b)
    (e1 : MotifEdge b c) : 9 ∉ c.motif := by
  intro h9
  have hnone := long_cap_two_step_no_nine n 0
  have h0 := (motif_edge_sound e0 0).2
  have h1 := (motif_edge_sound e1 (0 + e0.added)).2
  rw [h0, h1] at hnone
  exact hnone (motif_mem_word c ((0 + e0.added) + e1.added) 9 h9)

theorem long_cap_four_step_no_nine (n k : Nat) :
    9 ∉ (stepWord (stepWord (stepWord (stepWord
      ((⟨[6,4], [9], 10 :: 0 :: motifPower [0] (n + 1), some 0⟩ : Frame).word k))))).pairs := by
  obtain ⟨e0, ho0, hp0, hf0, hl0, hm0, hr0, hb0, ha0, hla0, hra0, hs0⟩ :=
    nine_fixed_prefix_long_cap_edges (n + 1)
  obtain ⟨e1, ho1, hp1, hf1, hb1, ha1, hla1, hra1, hs1⟩ :=
    nine_long_cap_has_preserving_successor n
  rw [(hs0 k).2, (hs1 k).2]
  exact long_cap_two_step_no_nine (n + 1) k

theorem long_cap_four_edges_lose_nine (n : Nat) {b c d z : Frame}
    (e0 : MotifEdge
      (⟨[6,4], [9], 10 :: 0 :: motifPower [0] (n + 1), some 0⟩ : Frame) b)
    (e1 : MotifEdge b c) (e2 : MotifEdge c d) (e3 : MotifEdge d z) :
    9 ∉ z.motif := by
  intro h9
  have hnone := long_cap_four_step_no_nine n 0
  have h0 := (motif_edge_sound e0 0).2
  have h1 := (motif_edge_sound e1 (0 + e0.added)).2
  have h2 := (motif_edge_sound e2 ((0 + e0.added) + e1.added)).2
  have h3 := (motif_edge_sound e3 (((0 + e0.added) + e1.added) + e2.added)).2
  rw [h0, h1, h2, h3] at hnone
  exact hnone (motif_mem_word z
    ((((0 + e0.added) + e1.added) + e2.added) + e3.added) 9 h9)

#print axioms P196.OriginalMotifNineLongCapEscape.long_cap_two_step_no_nine
#print axioms P196.OriginalMotifNineLongCapEscape.long_cap_two_edges_lose_nine
#print axioms P196.OriginalMotifNineLongCapEscape.long_cap_four_step_no_nine
#print axioms P196.OriginalMotifNineLongCapEscape.long_cap_four_edges_lose_nine

end P196.OriginalMotifNineLongCapEscape
