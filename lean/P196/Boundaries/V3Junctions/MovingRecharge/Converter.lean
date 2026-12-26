import P196.Boundaries.V3Junctions.NeutralChannel.RightCap
import P196.Boundaries.V3Junctions.NeutralChannel.Recharge

/-! One explicit moving neutral/V3 interface, coupled to the already checked
LEFT recharge component.  Both complete raw junction identities hold, but
the next actual channel carries are both one.  No accepted cycle is claimed. -/
namespace V3MovingRecharge
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NeutralChannel.Recharge
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def R0 : List Nat := [4,9,14,2,9,10]
def R1 : List Nat := [14,14,4,7,12,0]
def R2 : List Nat := [15,4,1] ++ V 4

def A0 (P : List Nat) (w y : Nat) : List Nat := P ++ [w,y,14]
def A1 (P : List Nat) (w y : Nat) : List Nat := leftEven 2 (A0 P w y) 1 0
def A2 (P : List Nat) (w : Nat) : List Nat :=
  leftOdd 3 (leftPrefix 2 P w) 0 ++ [10 + lowCarry 3 (leftPrefix 2 P w),14]

theorem literal_conversion :
    highCarry 2 R0 = 0 ∧ capIn 2 R0 = 1 ∧
    capNext 2 R0 = R1 ∧ capPort 2 R0 = V 3 ∧
    highCarry 3 R1 = 1 ∧ capIn 3 R1 = 0 ∧
    capNext 3 R1 = List.replicate 3 9 ++ [15,4,1] ∧
    capPort 3 R1 = V 4 ∧ highCarry 4 R2 = 1 := by decide +kernel

theorem word_bound (A R : List Nat) (q : Nat)
    (hA : ∀ x ∈ A, x ≤ 18) (hR : ∀ x ∈ R, x ≤ 18) :
    ∀ x ∈ word A q R, x ≤ 18 := by
  intro x hx
  simp only [word, List.mem_append] at hx
  rcases hx with hx | hx | hx
  · exact hA x hx
  · have hx9 : x = 9 := (List.mem_replicate.mp hx).2
    omega
  · exact hR x hx

private theorem source_bound (P : List Nat) (w y : Nat)
    (hP : ∀ x ∈ P, x ≤ 18) (hw : w = 3 ∨ w = 12) (hy : y = 2 ∨ y = 11) :
    ∀ x ∈ A0 P w y, x ≤ 18 := by
  intro x hx
  simp only [A0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | rfl | rfl | rfl
  · exact hP x hx
  · omega
  · omega
  · decide

private theorem first_left_bound (P : List Nat) (w y : Nat)
    (hP : ∀ x ∈ P, x ≤ 18) (hw : w = 3 ∨ w = 12) (hy : y = 2 ∨ y = 11) :
    ∀ x ∈ A1 P w y, x ≤ 18 := by
  have hs := even_recharge_shape 2 P w y hP hw hy
  change A1 P w y = leftPrefix 2 P w ++ [5,7,4] at hs
  rw [hs]
  intro x hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | rfl | rfl | rfl
  · exact leftPrefix_bounded 2 P w x hx
  all_goals decide

/-- The even edge is the complete original raw junction equation. -/
theorem first_complete_raw (P : List Nat) (w y q : Nat)
    (hP : ∀ x ∈ P, x ≤ 18) (hw : w = 3 ∨ w = 12) (hy : y = 2 ∨ y = 11) :
    mwNextJ 10 (B 2) (U 2) (word (A0 P w y) (q + 1) R0) (V 2) (C 2) =
      U 3 ++ (word (A1 P w y) q R1 ++ V 3) := by
  have hlo : lowCarry 2 (A0 P w y) = 1 := source_low_exit 2 P w y hP hw hy
  have hR : ∀ x ∈ R0, x ≤ 18 := by decide
  have hj := word_bound (A0 P w y) R0 (q + 1) (source_bound P w y hP hw hy) hR
  have hop : lowCarry 2 (A0 P w y) + highCarry 2 R0 = 1 := by
    rw [hlo, literal_conversion.1]
  have h := cap_even_transport 2 (A0 P w y) [4,9,14,2,9] q 10 (by decide) hj hop
  change mwNextJ 10 (B 2) (U 2) (word (A0 P w y) (q + 1) R0) (V 2) (C 2) =
    U 3 ++ (leftEven 2 (A0 P w y) (capIn 2 R0) (highCarry 2 R0) ++
      (List.replicate q 9 ++ (capNext 2 R0 ++ capPort 2 R0))) at h
  rw [literal_conversion.1, literal_conversion.2.1,
    literal_conversion.2.2.1, literal_conversion.2.2.2.1] at h
  simpa only [A1, word, List.append_assoc] using h

/-- The odd edge emits three RIGHT neutral cells.  The V4 port is absorbed
into the next right cap, so its inner-band trim is zero on this edge. -/
theorem second_complete_raw (P : List Nat) (w y q : Nat)
    (hP : ∀ x ∈ P, x ≤ 18) (hw : w = 3 ∨ w = 12) (hy : y = 2 ∨ y = 11) :
    mwNextJ 10 (B 3) (U 3) (word (A1 P w y) q R1) (V 3) (C 3) =
      leftPort 3 (norm 10 (A1 P w y).reverse 1).2 ++
        word (A2 P w) (q + 4) R2 := by
  have hp := paired_left_recharge 2 P w y hP hw hy
  have hlo : lowCarry 3 (A1 P w y) = 0 := hp.2.1
  have hR : ∀ x ∈ R1, x ≤ 18 := by decide
  have hj := word_bound (A1 P w y) R1 q (first_left_bound P w y hP hw hy) hR
  have hhi : highCarry 3 R1 = 1 := literal_conversion.2.2.2.2.1
  have hop : lowCarry 3 (A1 P w y) + highCarry 3 R1 = 1 := by rw [hlo, hhi]
  have h := cap_odd_transport 3 (A1 P w y) R1 q (by decide) hj hop
  rw [hhi, literal_conversion.2.2.2.2.2.2.1,
    literal_conversion.2.2.2.2.2.2.2.1] at h
  have hl := recharge_counter_identity 2 P w y q hP hw hy
  change leftOdd 3 (A1 P w y) 1 ++ List.replicate q 9 =
    A2 P w ++ List.replicate (q + 1) 9 at hl
  have hn : List.replicate (q + 1) 9 ++ List.replicate 3 9 =
      List.replicate (q + 4) 9 := by rw [List.replicate_append_replicate]
  rw [← List.append_assoc (leftOdd 3 (A1 P w y) 1), hl] at h
  simpa only [word, R2, List.append_assoc, ← hn] using h

private theorem leftOdd_bound (t : Nat) (P : List Nat) (d : Nat) :
    ∀ x ∈ leftOdd t P d, x ≤ 18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro x hx
    have h := norm_digit_lt 10 (by decide) P (mwcU 10 (B t) (U t)) x hx
    omega
  · intro x hx
    have h := norm_digit_lt 10 (by decide) P.reverse d x (List.mem_reverse.mp hx)
    omega

theorem restored_left_carry (P : List Nat) (w : Nat) : lowCarry 4 (A2 P w) = 1 := by
  have hb := leftPrefix_bounded 2 P w
  have hk : lowCarry 3 (leftPrefix 2 P w) ≤ 1 :=
    norm_carry_le_one 10 (by decide) _ _ hb (background_hyp 3 _ hb).cU_le
  have hl : lowCarry 4 (leftOdd 3 (leftPrefix 2 P w) 0) ≤ 1 :=
    norm_carry_le_one 10 (by decide) (leftOdd 3 (leftPrefix 2 P w) 0) _
      (leftOdd_bound 3 (leftPrefix 2 P w) 0)
      (background_hyp 4 (leftOdd 3 (leftPrefix 2 P w) 0)
        (leftOdd_bound 3 (leftPrefix 2 P w) 0)).cU_le
  rcases (by omega : lowCarry 3 (leftPrefix 2 P w) = 0 ∨
    lowCarry 3 (leftPrefix 2 P w) = 1) with hk | hk
  all_goals
    rcases (by omega : lowCarry 4 (leftOdd 3 (leftPrefix 2 P w) 0) = 0 ∨
      lowCarry 4 (leftOdd 3 (leftPrefix 2 P w) 0) = 1) with hl | hl
    all_goals
      change (norm 10 (leftOdd 3 (leftPrefix 2 P w) 0) (mwcU 10 (B 4) (U 4))).2 = _ at hl
      simp [A2, lowCarry, norm_append, norm_cons, norm_nil, hl,
        show (norm 10 (leftPrefix 2 P w) (mwcU 10 (B 3) (U 3))).2 = _ from hk]

/-- The exact coupled output cannot preserve a neutral channel on the next
edge: its actual inlets are both one, independently of the remaining prefix. -/
theorem next_opposition_fails (P : List Nat) (w : Nat) :
    lowCarry 4 (A2 P w) + highCarry 4 R2 = 2 ∧
      lowCarry 4 (A2 P w) + highCarry 4 R2 ≠ 1 := by
  rw [restored_left_carry, literal_conversion.2.2.2.2.2.2.2.2]
  decide

/-- Exact full symmetric-word accounting for the V tile absorbed in R2. -/
theorem absorbed_tile_identity (B0 U0 C0 A : List Nat) (a k q : Nat) :
    mwtm B0 U0 (word A q R2) (V 4) C0 a k =
      mwtm B0 U0 (word A q [15,4,1]) (V 4) C0 a (k + 1) := by
  have h := mwtm_trim B0 U0 (word A q [15,4,1]) (V 4) C0 0 0 1 0 a k
  simpa [rp, word, R2, List.append_assoc] using h

/-- The existing centre supplies one V3 tile in twelve steps.  This ledger
would pay for one zero inner trim; it does not provide the missing cap cycle. -/
theorem centre_replenishment_12 :
    ((List.range 12).map (fun i => pC (2 + i))).sum = 13 ∧
    ((List.range 12).map (fun i => (if i = 1 then 0 else 1) + pC (2 + i))).sum = 24 := by
  decide +kernel

#print axioms literal_conversion
#print axioms first_complete_raw
#print axioms second_complete_raw
#print axioms restored_left_carry
#print axioms next_opposition_fails
#print axioms absorbed_tile_identity
#print axioms centre_replenishment_12
end V3MovingRecharge
