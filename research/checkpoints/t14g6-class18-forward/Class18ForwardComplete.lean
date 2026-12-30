import Class18ForwardGate0
import Class18ForwardGate5
import Class18ForwardGate10
import Class18ForwardGate15
import Class18ForwardGate20
import Class18ForwardGate25
import Class18ForwardGate30
import Class18ForwardGate35
import Class18ForwardGate40
import Class18ForwardGate45
import Class18ForwardGate50
import ColumnBoundaryStackPadding
import FourteenG6Class16Complete
namespace Fusion196.Class18ForwardComplete
open Fusion196.Class18ForwardData Fusion196.ColumnBoundaryFiniteForward Fusion196.Class18BackCriterion
open Fusion196.ColumnBoundaryRing Fusion196.ColumnBoundaryBackward Fusion196.ColumnBoundaryBackReach
open Fusion196.Class18BackInitialData (s4 target)
open Fusion196.ColumnBoundaryStackPadding (back_live_stack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false
def allCerts : List (Fin 53 × ChildCert 53) := Class18ForwardGate0.certs ++ Class18ForwardGate5.certs ++ Class18ForwardGate10.certs ++ Class18ForwardGate15.certs ++ Class18ForwardGate20.certs ++ Class18ForwardGate25.certs ++ Class18ForwardGate30.certs ++ Class18ForwardGate35.certs ++ Class18ForwardGate40.certs ++ Class18ForwardGate45.certs ++ Class18ForwardGate50.certs
theorem all_checked : allCerts.all (fun p=>checkForward g states ranks p.1 p.2)=true := by
  simp only [allCerts,List.all_append,Class18ForwardGate0.checked,Class18ForwardGate5.checked,Class18ForwardGate10.checked,Class18ForwardGate15.checked,Class18ForwardGate20.checked,Class18ForwardGate25.checked,Class18ForwardGate30.checked,Class18ForwardGate35.checked,Class18ForwardGate40.checked,Class18ForwardGate45.checked,Class18ForwardGate50.checked,Bool.and_self]
theorem all_indices : allCerts.map Prod.fst=List.finRange 53 := by decide +kernel
theorem forward_closed (i : Fin 53) (a : Col 14) (hl : Live (step g (states i) a)) :
    ∃ j, step g (states i) a=states j ∧ ranks i<ranks j := by
  have hm : i∈List.finRange 53 := by
    have hk : i.val<(List.finRange 53).length := by rw [List.length_finRange];exact i.isLt
    apply List.mem_iff_getElem.mpr
    refine ⟨i.val,hk,?_⟩
    apply Fin.ext
    simp
  rw [←all_indices] at hm
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
  have hc := List.all_eq_true.mp all_checked _ hp
  subst i
  exact forward_sound g states ranks p.1 p.2 hc a hl

theorem rank_bound : ∀ i : Fin 53,ranks i≤2 := by decide +kernel

def seedIndex (i : Fin 10) : Fin 53 := ⟨([0,3,1,2,4,5,9,18,19,20] : List Nat)[i.val]! % 53,by omega⟩
theorem seed_eq (i : Fin 10) : s4 i.val=states (seedIndex i) := by
  have h : ∀ (j : Fin 10) (t : Fin 14),s4 j.val t=states (seedIndex j) t := by decide +kernel
  exact funext (h i)

theorem no_back (i : Fin 10) (x : Nat) (hx : x=6∨x=12) : ¬Back g (target x) (s4 i.val) := by
  intro h
  have hloop := stable_boundary_self g (phase x) (phase_values x hx) (phase_next x hx)
  have hl : Live (target x) := fun j=>stable_live _ _ (phase_values x hx j)
  obtain ⟨cs,hlen,hstack⟩ := back_live_stack g (s4 i.val) (target x) (stableCol (phase x) (phase_values x hx)) hloop hl h 3
  rw [seed_eq i] at hstack
  have hb := rank_stack_bound g states ranks 2 rank_bound forward_closed (seedIndex i) cs hstack
  omega
#print axioms all_checked
#print axioms all_indices
#print axioms forward_closed
#print axioms rank_bound
#print axioms seed_eq
#print axioms no_back
end Fusion196.Class18ForwardComplete
