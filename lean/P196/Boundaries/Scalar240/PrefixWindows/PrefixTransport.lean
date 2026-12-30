import P196.Boundaries.Scalar240.OuterColumns.ExceptionalPrefix

/-! Port-only transport of the partial checker. Source, destination and
inward carry remain fixed arguments; actual rows and scalar carries at
different times are not identified. The time guard remains explicit. -/
namespace W20ScalarT240.ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem exterior_add80 (t : Nat) :
    clock (t + 80) = clock t ∧ advance (t + 80) = advance t ∧
    leftLow (t + 80) (cut (t + 80)) = leftLow t (cut t) ∧
    leftHigh (t + 80) (cut (t + 80)) = leftHigh t (cut t) ∧
    leftHighDigit (t + 80) (cut (t + 80) + 19) = leftHighDigit t (cut t + 19) ∧
    (leftRow ((t + 80 + 1) % 240)).getD (cut (t + 80) % 20) 0 =
      (leftRow ((t + 1) % 240)).getD (cut t % 20) 0 := by
  have h2 : (t + 80) % 2 = t % 2 := by omega
  have h4 : (t + 80) % 4 = t % 4 := by omega
  have h8 : (t + 80) % 8 = t % 8 := by omega
  have hn8 : ((t + 80 + 1) % 240) % 8 = ((t + 1) % 240) % 8 := by omega
  have hc : cut (t + 80) = cut t + 20 := by simp only [cut]; omega
  have h0 : cut (t + 80) % 20 = cut t % 20 := by rw [hc]; omega
  have h19 : (cut (t + 80) + 19) % 20 = (cut t + 19) % 20 := by rw [hc]; omega
  have h20 : (cut (t + 80) + 19 + 1) % 20 = (cut t + 19 + 1) % 20 := by rw [hc]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [clock, h2]
  · simp only [advance, h4]
  · simp only [leftLow, leftRow, h8, h0]
  · simp only [leftHigh, leftRow, h8, h0]
  · simp only [leftHighDigit, leftHigh, leftRow, h8, h19, h20]
  · simp only [leftRow, hn8, h0]

/-- The inward carry is supplied unchanged while the exterior ports repeat. -/
theorem partialRaw_add80 (t : Nat) (src : List Nat) (inward : Nat) :
    partialRaw (t + 80) src inward = partialRaw t src inward := by
  rcases exterior_add80 t with ⟨hg, _hm, hlo, _hhi, hp, _hb⟩
  simp only [partialRaw, hg, hlo, hp]

/-- The relation transports to the next lap while both phases stay below240. -/
theorem partialEdgeB_add80 (t : Nat) (src dst : List Nat) (inward : Nat)
    (ht : t < 160) :
    partialEdgeB (t + 80) src dst inward = partialEdgeB t src dst inward := by
  rcases exterior_add80 t with ⟨_hg, hm, _hlo, hhi, _hp, hb⟩
  have ht0 : t < 240 := by omega
  have ht80 : t + 80 < 240 := by omega
  have hd0 : decide (t < 240) = true := by simp [ht0]
  have hd80 : decide (t + 80 < 240) = true := by simp [ht80]
  simp only [partialEdgeB, hd0, hd80, partialRaw_add80, hm, hhi, hb]

/-- Two applications of port transport reach the third lap. -/
theorem partialEdgeB_add160 (t : Nat) (src dst : List Nat) (inward : Nat)
    (ht : t < 80) :
    partialEdgeB (t + 160) src dst inward = partialEdgeB t src dst inward := by
  have h1 := partialEdgeB_add80 (t + 80) src dst inward (by omega)
  have h0 := partialEdgeB_add80 t src dst inward (by omega)
  have he : t + 80 + 80 = t + 160 := by omega
  rw [he] at h1
  exact h1.trans h0

#print axioms partialRaw_add80
#print axioms partialEdgeB_add80
#print axioms partialEdgeB_add160

end W20ScalarT240.ExceptionalPrefix
