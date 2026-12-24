import P196.V3LateRefill.OriginalTerminal15

/-! In the attained original source class, the first linked carry forces
the other three. This preserves complete-prefix semantics; no inlet is
chosen independently of its actual earlier word. -/
namespace V3LateRefill.SourceGuardCollapse
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
open V3ComplementBuffer.Buffer V3ComplementBuffer.Boundary
open V3PostRefillContinuation.LeftPacket
open V3LateRefill.AfterRefundPort
open V3LateRefill.SourceTerminalData
open V3LateRefill.SourceTerminalSemantics
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem forced_exits_checked :
    ([12,13,14] : List Nat).all (fun i => (table i).all (fun S =>
      [0,1].all (fun c =>
        decide ((norm 10 S c).2=(if i=13 then 1 else 0)))))=true := by
  decide +kernel

theorem forced_exit_of_mem (i c : Nat) (S : List Nat)
    (hi : i∈[12,13,14]) (hS : S∈table i) (hc : c≤1) :
    (norm 10 S c).2=(if i=13 then 1 else 0) := by
  have h0 := List.all_eq_true.mp forced_exits_checked i hi
  have h1 := List.all_eq_true.mp h0 S hS
  have hc' : c∈[0,1] := by simp; omega
  exact of_decide_eq_true (List.all_eq_true.mp h1 c hc')

theorem tracked_exit (i t : Nat) (W : List Nat)
    (hi : i∈[12,13,14]) (hW : ∀ z ∈ W,z≤18) (htrack : Tracks i W) :
    lowCarry t W=(if i=13 then 1 else 0) := by
  obtain ⟨S,hS,A,hword⟩ := htrack
  have hA : ∀ z ∈ A,z≤18 := by
    intro z hz
    apply hW z
    rw [hword]
    exact List.mem_append_left _ hz
  have hc : lowCarry t A≤1 :=
    norm_carry_le_one 10 (by decide) A _ hA (background_hyp t A hA).cU_le
  have h := forced_exit_of_mem i (lowCarry t A) S hi hS hc
  simpa only [hword,lowCarry,norm_append] using h

private theorem odd_bound (t d : Nat) (P : List Nat) :
    ∀ z ∈ leftOdd t P d,z≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P _ z hz
    omega
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P.reverse d z (List.mem_reverse.mp hz)
    omega

/-- Within the certified original remainder class, only the first of
the four linked carry equations is an additional condition. -/
theorem linked_of_first_carry (u : Nat) (K : List Nat)
    (hK : ∀ z ∈ K,z≤18) (hsource : Tracks 10 K)
    (hfirst : lowCarry u K=1) :
    PacketFourteen.LinkedCarries u K := by
  have h11 := odd_step 10 u K (by decide) hK hsource
    (by intro S c; rfl) (low_guard 10 u 1 K (by intro S c; rfl) hfirst)
  have h12raw := prefix_step 11 (u+1) 6 (leftOdd u K 1) (by decide)
    (odd_bound _ _ _) h11
    (by intro S c; rfl) (by intro S hS A hA; trivial)
  have h12 : Tracks 12 (PacketFourteen.stem11 u K) := h12raw
  have hsecond : lowCarry (u+2) (PacketFourteen.stem11 u K)=0 := by
    simpa using tracked_exit 12 (u+2) (PacketFourteen.stem11 u K)
      (by simp) (Recharge.leftPrefix_bounded _ _ _) h12
  have h13raw := odd_step 12 (u+2) (PacketFourteen.stem11 u K) (by decide)
    (Recharge.leftPrefix_bounded _ _ _) h12
    (by intro S c; rfl)
    (low_guard 12 (u+2) 0 _ (by intro S c; rfl) hsecond)
  have h13 : Tracks 13 (PacketFourteen.stem12 u K) := h13raw
  have hthird : lowCarry (u+3) (PacketFourteen.stem12 u K)=1 := by
    simpa using tracked_exit 13 (u+3) (PacketFourteen.stem12 u K)
      (by simp) (odd_bound _ _ _) h13
  have h14raw := prefix_step 13 (u+3) 9 (PacketFourteen.stem12 u K) (by decide)
    (odd_bound _ _ _) h13
    (by intro S c; rfl)
    (low_guard 13 (u+3) 1 _ (by intro S c; rfl) hthird)
  have h14 : Tracks 14 (PacketFourteen.stem13 u K) := h14raw
  have hfourth : lowCarry (u+4) (PacketFourteen.stem13 u K)=0 := by
    simpa using tracked_exit 14 (u+4) (PacketFourteen.stem13 u K)
      (by simp) (Recharge.leftPrefix_bounded _ _ _) h14
  exact ⟨hfirst,hsecond,hthird,hfourth⟩

theorem original_linked_iff_first_carry (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hlen : 2≤P.length)
    (hbit : carriedBit s P=1) :
    PacketFourteen.LinkedCarries (s+9) (remainder s P) ↔
      lowCarry (s+9) (remainder s P)=1 := by
  constructor
  · intro h
    exact h.1
  · intro h
    exact linked_of_first_carry _ _
      (Recharge.leftPrefix_bounded _ _ _)
      (OriginalTerminal15.original_remainder_tracks s P hs hP hlen hbit) h

theorem original_terminal_fifteen_of_first_carry (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hlen : 2≤P.length)
    (hbit : carriedBit s P=1) (hfirst : lowCarry (s+9) (remainder s P)=1) :
    ∃ Q : List Nat,PacketFourteen.finalStem (s+9) (remainder s P)=Q++[15] := by
  exact OriginalTerminal15.original_terminal_fifteen s P hs hP hlen hbit
    ((original_linked_iff_first_carry s P hs hP hlen hbit).mpr hfirst)

#print axioms forced_exit_of_mem
#print axioms tracked_exit
#print axioms linked_of_first_carry
#print axioms original_linked_iff_first_carry
#print axioms original_terminal_fifteen_of_first_carry
end V3LateRefill.SourceGuardCollapse
