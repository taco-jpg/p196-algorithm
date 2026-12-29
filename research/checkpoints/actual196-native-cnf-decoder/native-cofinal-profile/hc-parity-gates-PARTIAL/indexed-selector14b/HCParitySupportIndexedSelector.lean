import HCParitySupportSelection
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

theorem hc_quiet_prefix_count : hcQuietHPrefixes.length=152 := by decide +kernel
theorem hc_risk_pair_count : hcRiskHPairs.length=250 := by decide +kernel
def hcQuietAt (j : Fin 152) : Fin (223*29) :=
  hcQuietHPrefixes.get ⟨j.val,by rw [hc_quiet_prefix_count]; exact j.isLt⟩
def hcRiskAt (j : Fin 250) : Fin HCGraphHCount × Fin 2 :=
  hcRiskHPairs.get ⟨j.val,by rw [hc_risk_pair_count]; exact j.isLt⟩
theorem hc_quiet_at_mem (j : Fin 152) : hcQuietAt j∈hcQuietHPrefixes :=
  List.get_mem _ _
theorem hc_risk_at_mem (j : Fin 250) : hcRiskAt j∈hcRiskHPairs :=
  List.get_mem _ _

/-- Proposed direct index must match the ORIGINAL selected prefix or
    risky node/parity; no unchecked lookup or membership assertion. -/
def HCParityHIndexedSelectGate (i : Fin HCGraphHCount) (r : Fin 2) (code : Nat) : Prop :=
  if code=0 then (hcParitySupportHData i r).1=0
  else if hq : code<153 then
    (hcGraphHNode i).2.2=hcQuietAt ⟨code-1,by omega⟩
  else if hr : code<403 then
    (i,r)=hcRiskAt ⟨code-153,by omega⟩
  else False
instance (i : Fin HCGraphHCount) (r : Fin 2) (code : Nat) :
    Decidable (HCParityHIndexedSelectGate i r code) := by unfold HCParityHIndexedSelectGate; infer_instance

theorem hc_H_indexed_select_sound (i : Fin HCGraphHCount) (r : Fin 2) (code : Nat)
    (hg : HCParityHIndexedSelectGate i r code) : HCParityHSelectGate i r := by
  unfold HCParityHIndexedSelectGate at hg
  split at hg
  next => exact Or.inl hg
  next h0 =>
    split at hg
    next hq =>
      exact Or.inr (Or.inl (by rw [hg]; exact hc_quiet_at_mem _))
    next hq =>
      split at hg
      next hr =>
        exact Or.inr (Or.inr (by rw [hg]; exact hc_risk_at_mem _))
      next hr => contradiction

#print axioms hc_quiet_prefix_count
#print axioms hc_risk_pair_count
#print axioms hc_quiet_at_mem
#print axioms hc_risk_at_mem
#print axioms hc_H_indexed_select_sound
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
