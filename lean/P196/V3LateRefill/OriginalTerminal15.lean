import P196.V3LateRefill.SourceTerminalSemantics

/-! Every attained original source satisfying the exact phase14 linked
guards ends in15 after absorption. This is an all-width obstruction to
the proposed terminal16 repair within this original source construction.
Other representations and ordinary continuation remain open. -/
namespace V3LateRefill.OriginalTerminal15
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary V3RefillFibre.BufferedPair
open V3PostRefillContinuation.LeftPacket
open V3LateRefill.AfterRefundPort
open V3LateRefill.SourceTerminalData
open V3LateRefill.SourceTerminalSemantics
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem append_bound (P Q : List Nat)
    (hP : ∀ z ∈ P,z≤18) (hQ : ∀ z ∈ Q,z≤18) : ∀ z ∈ P++Q,z≤18 := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact hP z hz
  · exact hQ z hz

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

/-- The actual original remainder belongs to the certified suffix class.
The carriedBit guard is checked against the actual phase6 output. -/
theorem original_remainder_tracks (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hlen : 2≤P.length)
    (hbit : carriedBit s P=1) :
    Tracks 10 (remainder s P) := by
  let X0 := P++[14,14]
  let X2 := returnedPrefix s X0
  let X4 := advance (s+2) X2
  let X6 := V3PostRefillContinuation.LeftPacket.nextPrefix s P
  have hX0 : ∀ z ∈ X0,z≤18 := append_bound _ _ hP (by simp)
  have h0 : Tracks 0 X0 := initial_tracks P hP hlen
  have hb0 : (buffer s).headD 0=14 := by
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,hs,N76AssemblyMod11.innerBands]
  have hb1 : buffer (s+1)=[13,16,13] := by
    have ht : (s+1)%6=1 := by omega
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have h1raw := even_step 0 s 14 X0 [13,16,13] (by decide) hX0 h0
    (by intro S c; rfl) (by intro S hS A hA; trivial)
  have h1 : Tracks 1 (middle s X0++buffer (s+1)) := by
    simpa only [middle,hb0,hb1] using h1raw
  have hX1 : ∀ z ∈ middle s X0++buffer (s+1),z≤18 :=
    append_bound _ _ (Recharge.leftPrefix_bounded _ _ _) (buffer_bound _)
  have h2raw := odd_step 1 (s+1) (middle s X0++buffer (s+1)) (by decide) hX1 h1
    (by intro S c; rfl) (by intro S hS A hA; trivial)
  have h2 : Tracks 2 X2 := by simpa only [X2,returnedPrefix] using h2raw
  have hb2 : (buffer (s+2)).headD 0=8 := by
    have ht : (s+2)%6=2 := by omega
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have h3 := middle_step 2 (s+2) 8 X2 (by decide) hb2 (odd_bound _ _ _) h2
    (by intro S c; rfl) (by intro S hS A hA; trivial)
  have h4raw := odd_step 3 (s+3) (middle (s+2) X2) (by decide)
    (Recharge.leftPrefix_bounded _ _ _) h3
    (by intro S c; rfl) (by intro S hS A hA; trivial)
  have h4 : Tracks 4 X4 := by
    simpa only [X4,advance,Nat.add_assoc,Nat.reduceAdd] using h4raw
  have hb4 : (buffer (s+4)).headD 0=8 := by
    have ht : (s+4)%6=4 := by omega
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have h5 := middle_step 4 (s+4) 8 X4 (by decide) hb4 (odd_bound _ _ _) h4
    (by intro S c; rfl) (by intro S hS A hA; trivial)
  have hactual : X6.reverse.take 3=[8,8,14] := by
    dsimp only [X6]
    rw [(canonical_source_packet s P hs hP).2.2]
    simp [hbit,List.reverse_append,List.reverse_cons]
  have houtput : (leftOdd (s+5) (middle (s+4) X4) 1).reverse.take 3=[8,8,14] := by
    simpa only [X6,V3PostRefillContinuation.LeftPacket.nextPrefix,advance,
      X4,X2,X0,Nat.add_assoc,Nat.reduceAdd] using hactual
  have h6raw := odd_step 5 (s+5) (middle (s+4) X4) (by decide)
    (Recharge.leftPrefix_bounded _ _ _) h5
    (by intro S c; rfl) (source_guard (s+5) (middle (s+4) X4) houtput)
  have h6 : Tracks 6 X6 := by
    simpa only [X6,V3PostRefillContinuation.LeftPacket.nextPrefix,advance,
      X4,X2,X0,Nat.add_assoc,Nat.reduceAdd] using h6raw
  have hb6 : (buffer (s+6)).headD 0=14 := by
    have ht : (s+6)%6=0 := by omega
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have h7 := middle_step 6 (s+6) 14 X6 (by decide) hb6 (odd_bound _ _ _) h6
    (by intro S c; rfl) (by intro S hS A hA; trivial)
  have h8raw := odd_step 7 (s+7) (middle (s+6) X6) (by decide)
    (Recharge.leftPrefix_bounded _ _ _) h7
    (by intro S c; rfl) (by intro S hS A hA; trivial)
  have h8 : Tracks 8 (advance (s+6) X6) := by
    simpa only [advance,Nat.add_assoc,Nat.reduceAdd] using h8raw
  have hb8 : (buffer (s+8)).headD 0=8 := by
    have ht : (s+8)%6=2 := by omega
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have h9raw := middle_step 8 (s+8) 8 (advance (s+6) X6) (by decide) hb8
    (odd_bound _ _ _) h8
    (by intro S c; rfl) (by intro S hS A hA; trivial)
  have h9 : Tracks 9 (beforeNine s P) := by
    rw [beforeNine_eq_middle s P hs hP]
    exact h9raw
  have hw : beforeNine s P=remainder s P++[12,13,16] := by
    simp only [beforeNine,V3PostRefillContinuation.NextTrim.newPrefix,remainder,
      hbit,Nat.reduceMul,Nat.reduceAdd]
  exact cut_to_remainder _ _ h9 hw

/-- The linked carries are whole-word exits. Every compatible suffix
history has terminal15; the apparent terminal16 histories of weaker
radius-one relaxations are eliminated by the original-source linkage. -/
theorem linked_final_tracks (u : Nat) (K : List Nat)
    (hK : ∀ z ∈ K,z≤18) (hsource : Tracks 10 K)
    (hc : PacketFourteen.LinkedCarries u K) :
    Tracks 16 (PacketFourteen.finalStem u K) := by
  have h11 := odd_step 10 u K (by decide) hK hsource
    (by intro S c; rfl) (low_guard 10 u 1 K (by intro S c; rfl) hc.1)
  have h12raw := prefix_step 11 (u+1) 6 (leftOdd u K 1) (by decide)
    (odd_bound _ _ _) h11
    (by intro S c; rfl) (by intro S hS A hA; trivial)
  have h12 : Tracks 12 (PacketFourteen.stem11 u K) := h12raw
  have h13raw := odd_step 12 (u+2) (PacketFourteen.stem11 u K) (by decide)
    (Recharge.leftPrefix_bounded _ _ _) h12
    (by intro S c; rfl)
    (low_guard 12 (u+2) 0 _ (by intro S c; rfl) hc.2.1)
  have h13 : Tracks 13 (PacketFourteen.stem12 u K) := h13raw
  have h14raw := prefix_step 13 (u+3) 9 (PacketFourteen.stem12 u K) (by decide)
    (odd_bound _ _ _) h13
    (by intro S c; rfl)
    (low_guard 13 (u+3) 1 _ (by intro S c; rfl) hc.2.2.1)
  have h14 : Tracks 14 (PacketFourteen.stem13 u K) := h14raw
  have h15raw := odd_step 14 (u+4) (PacketFourteen.stem13 u K) (by decide)
    (Recharge.leftPrefix_bounded _ _ _) h14
    (by intro S c; rfl)
    (low_guard 14 (u+4) 0 _ (by intro S c; rfl) hc.2.2.2)
  have h15 : Tracks 15 (PacketFourteen.stem14 u K) := h15raw
  exact prefix_step 15 (u+5) 17 (PacketFourteen.stem14 u K) (by decide)
    (odd_bound _ _ _) h15
    (by intro S c; rfl) (by intro S hS A hA; trivial)

/-- All-width original-source obstruction to the proposed terminal16
repair. The only suffix-length premise is two original coefficients. -/
theorem original_terminal_fifteen (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hlen : 2≤P.length)
    (hbit : carriedBit s P=1)
    (hc : PacketFourteen.LinkedCarries (s+9) (remainder s P)) :
    ∃ Q : List Nat,
      PacketFourteen.finalStem (s+9) (remainder s P)=Q++[15] := by
  have hsource := original_remainder_tracks s P hs hP hlen hbit
  have hK : ∀ z ∈ remainder s P,z≤18 := Recharge.leftPrefix_bounded _ _ _
  exact final_word_terminal _ (linked_final_tracks (s+9) (remainder s P) hK hsource hc)

/-- The same original U-source assumption used by the complete physical
edges already supplies the required two-coefficient source length. -/
theorem original_U_terminal_fifteen (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P)
    (hbit : carriedBit s P=1)
    (hc : PacketFourteen.LinkedCarries (s+9) (remainder s P)) :
    ∃ Q : List Nat,
      PacketFourteen.finalStem (s+9) (remainder s P)=Q++[15] := by
  have hlen : 2≤P.length := by
    obtain ⟨A,hA⟩ := hU
    have hl := congrArg List.length hA
    simp only [List.length_append,(background_sizes s).1] at hl
    omega
  exact original_terminal_fifteen s P hs hP hlen hbit hc

theorem no_original_terminal_sixteen (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P)
    (hbit : carriedBit s P=1)
    (hc : PacketFourteen.LinkedCarries (s+9) (remainder s P)) :
    ∀ Q : List Nat,
      PacketFourteen.finalStem (s+9) (remainder s P)≠Q++[16] := by
  obtain ⟨R,hR⟩ := original_U_terminal_fifteen s P hs hP hU hbit hc
  intro Q hQ
  rw [hR] at hQ
  have h := congrArg (fun W : List Nat => W.reverse.headD 0) hQ
  simpa [List.reverse_append,List.reverse_cons] using h

#print axioms original_remainder_tracks
#print axioms linked_final_tracks
#print axioms original_terminal_fifteen
#print axioms original_U_terminal_fifteen
#print axioms no_original_terminal_sixteen
end V3LateRefill.OriginalTerminal15
