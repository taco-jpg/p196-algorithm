import P196.N228RootPrefix173Third.Basic
import P196.N228RootPrefix1730.Exclusion
import P196.N228ClosingPrefix173.First228

namespace N228RootPrefix173Combined
open N228RootPrefix173Third
set_option Elab.async false
set_option maxHeartbeats 8000000

def supportedPairs : List (Nat × Nat) :=
  allowedPairs.filter (fun p => decide (p.1≤10))

theorem supported_count : supportedPairs.length=33 := by decide +kernel

private theorem third_projection_checked :
    allowedPairs.all (fun p => decide (p.1≤10 → p.1∈[1,5,6,7,10]))=true := by
  decide +kernel

/-- Four specified root cells, arbitrary remaining tail, and each original lap. -/
theorem first228_pair173_supported (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (c d : Nat) (T : List Nat)
    (hroot : Q (76*k.val) = [17,3,c,d]++T) : (c,d)∈supportedPairs := by
  have hc : c≠0 := by
    intro hz
    subst c
    exact N228RootPrefix1730.first228_no_prefix1730 Q h k (d::T) hroot
  have hp := first228_pair173_allowed Q h k c d T hc hroot
  have hb := N228ClosingPrefix173.first228_prefix173_third_le_ten Q h k c (d::T) hroot
  exact List.mem_filter.mpr ⟨hp,by simpa using hb⟩

theorem first228_pair173_third_options (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (c d : Nat) (T : List Nat)
    (hroot : Q (76*k.val) = [17,3,c,d]++T) : c∈[1,5,6,7,10] := by
  have hs := first228_pair173_supported Q h k c d T hroot
  obtain ⟨hp,hb⟩ := List.mem_filter.mp hs
  have ht := List.all_eq_true.mp third_projection_checked (c,d) hp
  exact (of_decide_eq_true ht) (of_decide_eq_true hb)

#print axioms first228_pair173_supported
#print axioms first228_pair173_third_options
end N228RootPrefix173Combined
