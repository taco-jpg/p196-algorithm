import P196.Boundaries.Scalar240.FifthColumn.FifthFinite
import P196.Boundaries.Scalar240.FifthColumn.FifthRankConsumer

/-! The full checked Fifth domain and its advertised projections apply to
all240 original cap rows. The original width condition remains explicit. -/
namespace W20ScalarT240
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option Elab.async false

attribute [local irreducible] fourthStages fourthDomain fifthPackedData
  fifthFinalTable fifthFourthTable fifthPairTable

theorem caps_fifth_domains (width : Nat) (rows : List (List Nat))
    (hw : 5≤width) (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    fifthRowCode width rows t∈fifthDomain (t%12) :=
  caps_fifth_rank_domain fifth_nodes_checked fifthDomain
    fifth_rank_zero_final_checked width rows hw h t ht

theorem caps_fifth_projected_fourth (width : Nat) (rows : List (List Nat))
    (hw : 5≤width) (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    fourthCode (fourthDigit width (rows.getD t []))
      (thirdDigit width (rows.getD t []))
      (penultDigit width (rows.getD t []))∈fifthFourthDomain (t%12) := by
  have hm := caps_fifth_domains width rows hw h t ht
  have hp := List.all_eq_true.mp (fifth_fourth_projection_mem ⟨t%12,by omega⟩)
    (fifthRowCode width rows t) hm
  have hc : fifthRowCode width rows t/19 =
      fourthCode (fourthDigit width (rows.getD t []))
        (thirdDigit width (rows.getD t []))
        (penultDigit width (rows.getD t [])) := by
    have hb := (caps_fifth_step width rows hw h t ht).1
    unfold fifthRowCode fifthCode fourthCode
    omega
  have hh := of_decide_eq_true hp
  rw [hc] at hh
  exact hh

theorem caps_fifth_projected_pairs (width : Nat) (rows : List (List Nat))
    (hw : 5≤width) (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    pairCode (thirdDigit width (rows.getD t []))
      (penultDigit width (rows.getD t []))∈fifthPairDomain (t%12) := by
  have hm := caps_fifth_projected_fourth width rows hw h t ht
  have hp := List.all_eq_true.mp (fifth_pair_projection_mem ⟨t%12,by omega⟩)
    (fourthCode (fourthDigit width (rows.getD t []))
      (thirdDigit width (rows.getD t []))
      (penultDigit width (rows.getD t []))) hm
  have hc : fourthCode (fourthDigit width (rows.getD t []))
      (thirdDigit width (rows.getD t []))
      (penultDigit width (rows.getD t []))/19 =
      pairCode (thirdDigit width (rows.getD t []))
        (penultDigit width (rows.getD t [])) := by
    have hb := (caps_fifth_step width rows hw h t ht).2.1
    unfold fourthCode pairCode
    omega
  have hh := of_decide_eq_true hp
  rw [hc] at hh
  exact hh

#print axioms caps_fifth_domains
#print axioms caps_fifth_projected_fourth
#print axioms caps_fifth_projected_pairs
end W20ScalarT240
