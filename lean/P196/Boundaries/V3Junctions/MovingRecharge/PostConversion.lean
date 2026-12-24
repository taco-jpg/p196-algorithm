import P196.Boundaries.V3Junctions.MovingRecharge.Converter

/-! Exact RIGHT continuation of the actual post-conversion cap. These are
conditional cap/port facts, not whole accepted edges. The first additional
moving trim is exposed explicitly instead of silently consuming a V reserve. -/
namespace V3MovingRecharge
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def post : Nat → List Nat
  | 0 => R2
  | n + 1 => capNext (4 + n) (post n)

theorem post_rows : (List.range 7).map post =
    [[15,4,1,4,10,10], [5,10,5,5,5,2], [12,0,11,10,10,4],
     [2,3,2,3,2,5], [5,6,4,6,4,10], [15,11,10,10,10,5],
     [11,4,2,2,1,11]] := by decide +kernel

theorem post_bounds : ∀ n : Fin 7, ∀ x ∈ post n.val, x ≤ 18 := by decide +kernel

theorem post_ports : ∀ n : Fin 6,
    capPort (4 + n.val) (post n.val) = V (5 + n.val) := by decide +kernel

theorem post_high_carries :
    (List.range 7).map (fun n => highCarry (4 + n) (post n)) = [1,0,1,0,0,1,1] := by
  decide +kernel

def repaired : List Nat := [1,6,6,4,3,3,6,5,2]

theorem post_repair_data :
    post 6 = [11,4,2,2,1,11] ∧ highCarry 10 (post 6) = 1 ∧
    capIn 10 (post 6) = 0 ∧
    capNext 10 (post 6) = [1,6,6,4,3,3] ∧
    capPort 10 (post 6) = [6,5,2] ∧
    capPort 10 (post 6) ≠ V 11 ∧
    capNext 10 (post 6) ++ capPort 10 (post 6) = repaired ∧
    highCarry 11 repaired = 0 := by decide +kernel

/-- No unspecified LEFT cap can repair this fixed inner-port mismatch. -/
theorem post_fixed_port_failure (A K : List Nat) (q : Nat)
    (hJ : ∀ x ∈ word A q (post 6), x ≤ 18) :
    mwNextJ 10 (B 10) (U 10) (word A q (post 6)) (V 10) (C 10) ≠
      U 11 ++ (K ++ V 11) := by
  intro h
  have he : word A q [11,4,2,2,1] ++ [11] = word A q (post 6) := by
    rw [post_repair_data.1]
    simp only [word, List.append_assoc]
    rfl
  have hJ' : ∀ x ∈ word A q [11,4,2,2,1] ++ [11], x ≤ 18 := by
    simpa only [he] using hJ
  have h' : mwNextJ 10 (B 10) (U 10)
      (word A q [11,4,2,2,1] ++ [11]) (V 10) (C 10) =
        U 11 ++ (K ++ V 11) := by simpa only [he] using h
  have ht := tail_constraint 10 (word A q [11,4,2,2,1]) K 11 hJ' h'
  simp [tailAllowed] at ht

/-- The exact zero-inner-trim repair retains the non-V port in the new cap.
Its actual high exit is zero; no cap return or future LEFT port is assumed. -/
theorem post_moving_repair (A : List Nat) (q : Nat)
    (hJ : ∀ x ∈ word A (q + 1) (post 6), x ≤ 18)
    (hlo : lowCarry 10 A = 0) :
    mwNextJ 10 (B 10) (U 10) (word A (q + 1) (post 6)) (V 10) (C 10) =
      U 11 ++ word (leftEven 10 A 0 1) q repaired := by
  have hop : lowCarry 10 A + highCarry 10 (post 6) = 1 := by
    rw [hlo, post_repair_data.2.1]
  have hj' : ∀ x ∈ word A (q + 1) ([11,4,2,2,1] ++ [11]), x ≤ 18 := by
    simpa only [post_repair_data.1] using hJ
  have hop' : lowCarry 10 A + highCarry 10 ([11,4,2,2,1] ++ [11]) = 1 := by
    simpa only [post_repair_data.1] using hop
  have h := cap_even_transport 10 A [11,4,2,2,1] q 11 (by decide) hj' hop'
  change mwNextJ 10 (B 10) (U 10) (word A (q + 1) (post 6)) (V 10) (C 10) =
    U 11 ++ (leftEven 10 A (capIn 10 (post 6)) (highCarry 10 (post 6)) ++
      (List.replicate q 9 ++ (capNext 10 (post 6) ++ capPort 10 (post 6)))) at h
  rw [post_repair_data.2.1, post_repair_data.2.2.1,
    post_repair_data.2.2.2.2.2.2.1] at h
  exact h

/-- For the twelve-step block beginning at2, zero inner trims at3 and10
leave one missing V tile if every other inner trim remains one. A complete
return must compensate this deficit rather than treating it as free growth. -/
theorem post_budget_obligation :
    ((List.range 12).map (fun i =>
      (if i = 1 ∨ i = 8 then 0 else 1) + pC (2 + i))).sum + 1 = 2 * 12 := by
  decide +kernel

#print axioms post_rows
#print axioms post_bounds
#print axioms post_ports
#print axioms post_high_carries
#print axioms post_repair_data
#print axioms post_fixed_port_failure
#print axioms post_moving_repair
#print axioms post_budget_obligation
end V3MovingRecharge
