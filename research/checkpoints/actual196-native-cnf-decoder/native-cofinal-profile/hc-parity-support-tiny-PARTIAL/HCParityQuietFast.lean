import HCParityQuietCompat
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

def hcRaisedKeys : List Nat := [15,17,18,108,111,117,120,141,182,191,417,477,499]
theorem hc_all_override_keys : ∀ i∈overrideKeys, i∈hcRaisedKeys := by decide +kernel
theorem hc_raised_keys_exact : ∀ i∈hcRaisedKeys, i∈overrideKeys := by decide +kernel
def hcQuietIndex (i : Nat) : Bool := !(hcRaisedKeys.contains i)
theorem hc_quiet_index_sound (i : Nat) (h : hcQuietIndex i=true) : i∉overrideKeys := by
  intro hi
  have hk := hc_all_override_keys i hi
  have hb : hcRaisedKeys.contains i=true := List.contains_iff_mem.mpr hk
  simp [hcQuietIndex,hb] at h
  exact h hk

def hcQuietFast (b : Fin (223*29)) : Bool :=
  hcQuietIndex (overrideHIndex b) &&
    (List.range 19).all (fun q => hcQuietIndex (overrideHIndex (fullProfile.step b q)))
theorem hc_quiet_fast_sound (b : Fin (223*29)) (h : hcQuietFast b=true) : QuietH b := by
  unfold hcQuietFast at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h0,hall⟩ := h
  refine ⟨hc_quiet_index_sound _ h0,?_⟩
  intro q
  exact hc_quiet_index_sound _ (List.all_eq_true.mp hall q.val (List.mem_range.mpr q.isLt))

#print axioms hc_all_override_keys
#print axioms hc_raised_keys_exact
#print axioms hc_quiet_index_sound
#print axioms hc_quiet_fast_sound
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
