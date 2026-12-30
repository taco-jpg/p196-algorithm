import P196.Boundaries.V3Junctions.MovingRecharge.Consumed
import P196.Boundaries.V3Junctions.MovingRecharge.Converter

/-! One concrete all-length coupling of the consumed LEFT packet and the
existing three-emission RIGHT conversion. The14 packet is consumed; the
inner-band trim is zero on the second edge. No cap return is asserted. -/
namespace V3MovingRecharge.Coupled
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NeutralChannel.Recharge V3MovingRecharge.Consumed
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def L0 : List Nat := U 2 ++ [6,7,4]
def L1 : List Nat := leftEven 2 L0 0 1
def L2 : List Nat := returnedMirror 2 (U 2) 6
def A0 (k : Nat) : List Nat := word L0 (k + 1) [14]
def A1 (k : Nat) : List Nat := word L1 k [4,4]
def J0 (k q : Nat) : List Nat := word (A0 k) (q + 1) V3MovingRecharge.R0
def J1 (k q : Nat) : List Nat := word (A1 k) q V3MovingRecharge.R1
def J2 (k q : Nat) : List Nat := word L2 (k + q + 6) V3MovingRecharge.R2

private theorem l0_bound : ∀ x ∈ L0, x ≤ 18 := by decide +kernel
private theorem l1_bound : ∀ x ∈ L1, x ≤ 18 := by decide +kernel
private theorem u2_bound : ∀ x ∈ U 2, x ≤ 18 := by decide +kernel

theorem actual_left_port : leftPort 3 (norm 10 L1.reverse 0).2 = U 4 := by
  decide +kernel

private theorem packet_data (k : Nat) :
    lowCarry 2 (A0 k) = 1 ∧ lowCarry 3 (A1 k) = 0 ∧
      leftEven 2 (A0 k) 1 0 = A1 k ∧
      leftOdd 3 (A1 k) 1 = L2 ++ List.replicate (k + 3) 9 ∧
      lowCarry 4 L2 = 0 := by
  have hm := Mirror.paired_left_recharge 2 (U 2) 6 7 u2_bound (by decide) (by decide)
  have he := packet_even 2 k L0 hm.1
  have hc := consumed_pair 2 k (U 2) 6 7 u2_bound (by decide) (by decide)
  change leftEven 2 (A0 k) 1 0 = A1 k at he
  refine ⟨hc.1, ?_, he, ?_, hc.2.2.2⟩
  · exact packet_middle_exit 3 k L1 hm.2.1
  · simpa only [← he, A0, L0, L2, mirrorLeft] using hc.2.2.1

theorem first_complete_splice (k q : Nat) :
    mwNextJ 10 (B 2) (U 2) (J0 k q) (V 2) (C 2) =
      U 3 ++ (J1 k q ++ V 3) := by
  have hd := packet_data k
  have hA : ∀ x ∈ A0 k, x ≤ 18 := word_bound L0 [14] (k + 1) l0_bound (by decide)
  have hj := word_bound (A0 k) V3MovingRecharge.R0 (q + 1) hA (by decide)
  have hr := V3MovingRecharge.literal_conversion
  have hop : lowCarry 2 (A0 k) + highCarry 2 V3MovingRecharge.R0 = 1 := by
    rw [hd.1, hr.1]
  have h := cap_even_transport 2 (A0 k) [4,9,14,2,9] q 10 (by decide) hj hop
  change mwNextJ 10 (B 2) (U 2) (J0 k q) (V 2) (C 2) =
    U 3 ++ (leftEven 2 (A0 k) (capIn 2 V3MovingRecharge.R0)
      (highCarry 2 V3MovingRecharge.R0) ++
      (List.replicate q 9 ++ (capNext 2 V3MovingRecharge.R0 ++ capPort 2 V3MovingRecharge.R0))) at h
  rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hd.2.2.1] at h
  simpa only [J1, word, List.append_assoc] using h

/-- The complete second splice retains the absorbed V4 tile in R2, hence
uses zero inner-tile trim. All port conditions are already instantiated. -/
theorem second_complete_splice (k q : Nat) :
    mwNextJ 10 (B 3) (U 3) (J1 k q) (V 3) (C 3) = U 4 ++ J2 k q := by
  have hd := packet_data k
  have hA : ∀ x ∈ A1 k, x ≤ 18 := word_bound L1 [4,4] k l1_bound (by decide)
  have hj := word_bound (A1 k) V3MovingRecharge.R1 q hA (by decide)
  have hr := V3MovingRecharge.literal_conversion
  have hhi : highCarry 3 V3MovingRecharge.R1 = 1 := hr.2.2.2.2.1
  have hop : lowCarry 3 (A1 k) + highCarry 3 V3MovingRecharge.R1 = 1 := by
    rw [hd.2.1, hhi]
  have h := cap_odd_transport 3 (A1 k) V3MovingRecharge.R1 q (by decide) hj hop
  have hl : (norm 10 (A1 k).reverse 1).2 = (norm 10 L1.reverse 0).2 :=
    packet_odd_high_exit k L1
  rw [hhi, hl, actual_left_port, hr.2.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.2.1, hd.2.2.2.1] at h
  have hn : List.replicate (k + 3) 9 ++ (List.replicate q 9 ++ List.replicate 3 9) =
      List.replicate (k + q + 6) 9 := by
    rw [List.replicate_append_replicate, List.replicate_append_replicate]
    congr 1
    omega
  change mwNextJ 10 (B 3) (U 3) (J1 k q) (V 3) (C 3) = _ at h
  simpa only [J2, word, V3MovingRecharge.R2, List.append_assoc, ← hn] using h

theorem next_actual_opposition : lowCarry 4 L2 + highCarry 4 V3MovingRecharge.R2 = 1 := by
  rw [(packet_data 0).2.2.2.2, V3MovingRecharge.literal_conversion.2.2.2.2.2.2.2.2]

/-- Four more neutral coefficients remain after this pair, but one source14
was consumed and one V tile was absorbed. These are not returning caps. -/
theorem neutral_count_ledger (k q : Nat) :
    (k + q + 6) - ((k + 1) + (q + 1)) = 4 := by omega

#print axioms actual_left_port
#print axioms first_complete_splice
#print axioms second_complete_splice
#print axioms next_actual_opposition
#print axioms neutral_count_ledger
end V3MovingRecharge.Coupled
