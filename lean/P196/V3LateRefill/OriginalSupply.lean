import P196.V3LateRefill.OriginalSuffixFrame

/-! Uniform original-source supply for the late phase14 absorption.
The suffix16,4,7 supplies the later exact source guard for every bounded
earlier word and every original phase divisible by six. -/
namespace V3LateRefill.OriginalSupply
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary V3RefillFibre.BufferedPair
open V3PostRefillContinuation.LeftPacket
open V3LateRefill.OriginalSuffix V3LateRefill.AfterRefundPort
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def initial (A : List Nat) : List Nat := A++[16,4,7]

private theorem append_bound (P Q : List Nat)
    (hP : ∀ z ∈ P,z≤18) (hQ : ∀ z ∈ Q,z≤18) : ∀ z ∈ P++Q,z≤18 := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact hP z hz
  · exact hQ z hz

private theorem initial_bound (A : List Nat) (hA : ∀ z ∈ A,z≤18) :
    ∀ z ∈ initial A,z≤18 := append_bound _ _ hA (by simp)

private theorem buffer_bound (t : Nat) : ∀ z ∈ buffer t,z≤18 := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  omega

private theorem odd_bound (t d : Nat) (P : List Nat) :
    ∀ z ∈ leftOdd t P d,z≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P _ z hz
    omega
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P.reverse d z (List.mem_reverse.mp hz)
    omega

private theorem middle_tracks (i j t w : Nat) (W : List Nat)
    (hi : i<9) (hw : (buffer t).headD 0=w)
    (hW : ∀ z ∈ W,z≤18) (htrack : Tracks i W)
    (hstep : ∀ S ∈ table i, ∀ c : Nat, c≤1 → evenTail S w c∈table j) :
    Tracks j (middle t W) := by
  have h := even_tracks i j t w W [] hi hW htrack (by
    intro S hS c hc
    simpa only [List.append_nil] using hstep S hS c hc)
  simpa only [middle,hw,List.append_nil] using h

/-- Actual finite-word semantics for the certified suffix evolution.
The table carries represent the actual remainder exits, bounded by one. -/
theorem original_trace (s : Nat) (A : List Nat)
    (hs : s%6=0) (hA : ∀ z ∈ A,z≤18) :
    Tracks 6 (V3PostRefillContinuation.LeftPacket.nextPrefix s (initial A)) ∧
    Tracks 9 (beforeNine s (initial A)) := by
  let P := initial A
  let X0 := P++[14,14]
  let X2 := returnedPrefix s X0
  let X4 := advance (s+2) X2
  let X6 := V3PostRefillContinuation.LeftPacket.nextPrefix s P
  have hP : ∀ z ∈ P,z≤18 := initial_bound A hA
  have hX0 : ∀ z ∈ X0,z≤18 := append_bound _ _ hP (by simp)
  have h0 : Tracks 0 X0 := by
    refine ⟨[16,4,7,14,14],?_,A,?_⟩
    · simp only [table,List.mem_singleton]
    · simp only [X0,P,initial,List.append_assoc,List.cons_append,List.nil_append]
  have hb0 : (buffer s).headD 0=14 := by
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,hs,N76AssemblyMod11.innerBands]
  have hb1 : buffer (s+1)=[13,16,13] := by
    have ht : (s+1)%6=1 := by omega
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have h1raw := even_tracks 0 1 s 14 X0 [13,16,13] (by decide) hX0 h0 (by
    intro S hS c hc
    simpa only [operation,Nat.reduceAdd] using step_mem 0 c S (by decide) hS hc)
  have h1 : Tracks 1 (middle s X0++buffer (s+1)) := by
    simpa only [middle,hb0,hb1] using h1raw
  have hX1 : ∀ z ∈ middle s X0++buffer (s+1),z≤18 :=
    append_bound _ _ (Recharge.leftPrefix_bounded _ _ _) (buffer_bound _)
  have h2raw := odd_tracks 1 2 (s+1) (middle s X0++buffer (s+1)) hX1 h1 (by
    intro S hS c hc
    simpa only [operation,Nat.reduceAdd] using step_mem 1 c S (by decide) hS hc)
  have h2 : Tracks 2 X2 := by simpa only [X2,returnedPrefix] using h2raw
  have hb2 : (buffer (s+2)).headD 0=8 := by
    have ht : (s+2)%6=2 := by omega
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have h3 := middle_tracks 2 3 (s+2) 8 X2 (by decide) hb2
    (odd_bound _ _ _) h2 (by
      intro S hS c hc
      simpa only [operation,Nat.reduceAdd] using step_mem 2 c S (by decide) hS hc)
  have h4raw := odd_tracks 3 4 (s+3) (middle (s+2) X2)
    (Recharge.leftPrefix_bounded _ _ _) h3 (by
      intro S hS c hc
      simpa only [operation,Nat.reduceAdd] using step_mem 3 c S (by decide) hS hc)
  have h4 : Tracks 4 X4 := by
    simpa only [X4,advance,Nat.add_assoc,Nat.reduceAdd] using h4raw
  have hb4 : (buffer (s+4)).headD 0=8 := by
    have ht : (s+4)%6=4 := by omega
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have h5 := middle_tracks 4 5 (s+4) 8 X4 (by decide) hb4
    (odd_bound _ _ _) h4 (by
      intro S hS c hc
      simpa only [operation,Nat.reduceAdd] using step_mem 4 c S (by decide) hS hc)
  have h6raw := odd_tracks 5 6 (s+5) (middle (s+4) X4)
    (Recharge.leftPrefix_bounded _ _ _) h5 (by
      intro S hS c hc
      simpa only [operation,Nat.reduceAdd] using step_mem 5 c S (by decide) hS hc)
  have h6 : Tracks 6 X6 := by
    simpa only [X6,V3PostRefillContinuation.LeftPacket.nextPrefix,advance,
      X4,X2,X0,Nat.add_assoc,Nat.reduceAdd] using h6raw
  have hb6 : (buffer (s+6)).headD 0=14 := by
    have ht : (s+6)%6=0 := by omega
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have h7 := middle_tracks 6 7 (s+6) 14 X6 (by decide) hb6
    (odd_bound _ _ _) h6 (by
      intro S hS c hc
      simpa only [operation,Nat.reduceAdd] using step_mem 6 c S (by decide) hS hc)
  have h8raw := odd_tracks 7 8 (s+7) (middle (s+6) X6)
    (Recharge.leftPrefix_bounded _ _ _) h7 (by
      intro S hS c hc
      simpa only [operation,Nat.reduceAdd] using step_mem 7 c S (by decide) hS hc)
  have h8 : Tracks 8 (advance (s+6) X6) := by
    simpa only [advance,Nat.add_assoc,Nat.reduceAdd] using h8raw
  have hb8 : (buffer (s+8)).headD 0=8 := by
    have ht : (s+8)%6=2 := by omega
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have h9raw := middle_tracks 8 9 (s+8) 8 (advance (s+6) X6) (by decide) hb8
    (odd_bound _ _ _) h8 (by
      intro S hS c hc
      simpa only [operation,Nat.reduceAdd] using step_mem 8 c S (by decide) hS hc)
  have h9 : Tracks 9 (beforeNine s P) := by
    rw [beforeNine_eq_middle s P hs hP]
    exact h9raw
  exact ⟨h6,h9⟩

/-- A uniform original-source family reaches the exact three-symbol guard.
The resulting LinkedCarries are derived from this suffix for every earlier
bounded finite word; no newly selected source or carry is introduced. -/
theorem original_supply (s : Nat) (A : List Nat)
    (hs : s%6=0) (hA : ∀ z ∈ A,z≤18) :
    carriedBit s (initial A)=1 ∧
    (∃ M : List Nat,remainder s (initial A)=M++[16,9,9] ∧
      ∀ z ∈ M,z≤18) ∧
    PacketFourteen.LinkedCarries (s+9) (remainder s (initial A)) := by
  have hP := initial_bound A hA
  have htrace := original_trace s A hs hA
  obtain ⟨L,hL⟩ := suffix_six _ htrace.1
  have hpacket := canonical_source_packet s (initial A) hs hP
  have he := congrArg (fun W : List Nat => W.reverse.take 3) hpacket.2.2
  rw [hL] at he
  have hc : carriedBit s (initial A)=1 := by
    have hlist : [8,8,14]=[8,8,13+carriedBit s (initial A)] := by
      simpa [List.reverse_append,List.reverse_cons] using he
    simp only [List.cons.injEq,true_and,and_true] at hlist
    omega
  obtain ⟨M,hM⟩ := suffix_nine _ htrace.2
  have hb : beforeNine s (initial A)=remainder s (initial A)++[12,13,16] := by
    simp only [beforeNine,V3PostRefillContinuation.NextTrim.newPrefix,
      remainder,hc,Nat.reduceMul,Nat.reduceAdd]
  have heq : remainder s (initial A)++[12,13,16]=
      (M++[16,9,9])++[12,13,16] := by
    rw [←hb,hM]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have hr : remainder s (initial A)=M++[16,9,9] := List.append_cancel_right heq
  have hMb : ∀ z ∈ M,z≤18 := by
    intro z hz
    have hK : ∀ z ∈ remainder s (initial A),z≤18 :=
      Recharge.leftPrefix_bounded _ _ _
    apply hK z
    rw [hr]
    exact List.mem_append_left _ hz
  refine ⟨hc,⟨M,hr,hMb⟩,?_⟩
  rw [hr]
  exact SuffixSupply.three_symbol_supply (s+9) 16 M hMb (by decide) (by decide)

/-- Appending7 alone does not supply the linked guard for every original
prefix. This counterexample retains the full original U tile. -/
theorem short_suffix_failure :
    let P := U 0++[0,7]
    carriedBit 0 P=1 ∧
      ¬ PacketFourteen.LinkedCarries 9 (remainder 0 P) := by
  decide +kernel

#print axioms original_trace
#print axioms original_supply
#print axioms short_suffix_failure
end V3LateRefill.OriginalSupply
