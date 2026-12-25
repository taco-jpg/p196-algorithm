import Std

/-! Complete finite target enumeration for zero or one cropped target
coefficient. The target bit is independent; both binary values are kept. -/
namespace P196.FinitePrefixSuccessors

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1000

def cellCandidates (known raw : List Nat) (crop : Nat) : List (List Nat) :=
  if raw.take known.length=known then
    if crop=0 then [raw.drop known.length]
    else (List.range 19).map (fun z => raw.drop known.length++[z])
  else []

def successors (known raw : List Nat) (crop : Nat) : List (List Nat × Nat) :=
  (cellCandidates known raw crop).flatMap (fun Q => [(Q,0),(Q,1)])

/-- The moving case retains the unobserved final target coefficient. -/
theorem target_mem_cellCandidates (lead depth crop : Nat)
    (known raw Q : List Nat)
    (hdepth : 0<depth) (hcrop : crop≤1)
    (hknown : known.length=lead+crop) (hQ : Q.length=depth)
    (hbound : ∀ z, z∈Q → z≤18)
    (heq : raw=(known++Q).take (lead+depth)) :
    Q∈cellCandidates known raw crop := by
  have hk : known.length≤lead+depth := by omega
  have hfront : raw.take known.length=known := by
    rw [heq,List.take_take,Nat.min_eq_left hk,List.take_left]
  have htail : raw.drop known.length=Q.take (lead+depth-known.length) := by
    rw [heq,List.drop_take,List.drop_left]
  unfold cellCandidates
  rw [if_pos hfront]
  by_cases hc : crop=0
  · rw [if_pos hc]
    have hn : lead+depth-known.length=Q.length := by omega
    have ht : raw.drop known.length=Q := by
      rw [htail,hn,List.take_length]
    simp only [ht,List.mem_cons,List.not_mem_nil,or_false]
  · rw [if_neg hc]
    have hone : crop=1 := by omega
    have hn : lead+depth-known.length=Q.length-1 := by omega
    have hne : Q≠[] := by
      intro hz
      rw [hz,List.length_nil] at hQ
      omega
    apply List.mem_map.mpr
    refine ⟨Q.getLast hne,List.mem_range.mpr ?_,?_⟩
    · have hz := hbound (Q.getLast hne) (List.getLast_mem hne)
      omega
    · rw [htail,hn]
      exact List.take_append_getLast Q hne

/-- Enumerate both target bits before justified candidate-domain lookup. -/
theorem target_mem_successors (lead depth crop : Nat)
    (known raw Q : List Nat) (b : Nat)
    (hdepth : 0<depth) (hcrop : crop≤1)
    (hknown : known.length=lead+crop) (hQ : Q.length=depth)
    (hbound : ∀ z, z∈Q → z≤18) (hb : b≤1)
    (heq : raw=(known++Q).take (lead+depth)) :
    (Q,b)∈successors known raw crop := by
  unfold successors
  apply List.mem_flatMap.mpr
  refine ⟨Q,target_mem_cellCandidates lead depth crop known raw Q
    hdepth hcrop hknown hQ hbound heq,?_⟩
  have hbit : b=0 ∨ b=1 := by omega
  rcases hbit with rfl | rfl <;> simp

#print axioms target_mem_cellCandidates
#print axioms target_mem_successors

end P196.FinitePrefixSuccessors
