import Class16ForwardGate0
import Class16ForwardGate5
import Class16ForwardGate10
import Class16ForwardGate15
import Class16ForwardGate20
import Class16ForwardGate25
import Class16ForwardGate30
import Class16ForwardGate35
import Class16ForwardGate40
import Class16ForwardGate45
import Class16ForwardGate50
import Class16ForwardGate55
import Class16ForwardGate60
import Class16ForwardGate65
import Class16ForwardGate70
import Class16ForwardGate75
import Class16ForwardGate80
import Class16ForwardGate85
import Class16ForwardGate90
import Class16ForwardGate95
import Class16ForwardGate100
import Class16ForwardGate105
import Class16ForwardGate110
import Class16ForwardGate115
import Class16ForwardGate120
import Class16ForwardGate125
import Class16ForwardGate130
import Class16ForwardGate135
import Class16ForwardGate140
import Class16ForwardGate145
import Class16ForwardGate150
import Class16ForwardGate155
import Class16ForwardGate160
import Class16ForwardGate165
import Class16ForwardGate170
import Class16ForwardGate175
import Class16ForwardGate180
import Class16ForwardGate185
import Class16ForwardGate190
import Class16ForwardGate195
import Class16ForwardGate200
import Class16ForwardGate205
import Class16ForwardGate210
import Class16ForwardGate215
import Class16ForwardGate220
import Class16ForwardGate225
import Class16ForwardGate230
import Class16ForwardGate235
import Class16ForwardGate240
import Class16ForwardGate245
import Class16ForwardGate250
import Class16ForwardGate255
import Class16ForwardGate260
import Class16ForwardGate265
import Class16ForwardGate270
import Class16ForwardGate275
import Class16ForwardGate280
import Class16ForwardGate285
import Class16ForwardGate290
import Class16ForwardGate295
import Class16ForwardGate300
import ColumnBoundaryStackPadding
import FourteenG6Class3Complete
namespace Fusion196.Class16ForwardComplete
open Fusion196.Class16ForwardData Fusion196.ColumnBoundaryFiniteForward Fusion196.Class16BackCriterion
open Fusion196.ColumnBoundaryRing Fusion196.ColumnBoundaryBackward Fusion196.ColumnBoundaryBackReach
open Fusion196.Class16BackInitialData (s4 target)
open Fusion196.ColumnBoundaryStackPadding (back_live_stack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false
def allCerts : List (Fin 305 × ChildCert 305) := Class16ForwardGate0.certs ++ Class16ForwardGate5.certs ++ Class16ForwardGate10.certs ++ Class16ForwardGate15.certs ++ Class16ForwardGate20.certs ++ Class16ForwardGate25.certs ++ Class16ForwardGate30.certs ++ Class16ForwardGate35.certs ++ Class16ForwardGate40.certs ++ Class16ForwardGate45.certs ++ Class16ForwardGate50.certs ++ Class16ForwardGate55.certs ++ Class16ForwardGate60.certs ++ Class16ForwardGate65.certs ++ Class16ForwardGate70.certs ++ Class16ForwardGate75.certs ++ Class16ForwardGate80.certs ++ Class16ForwardGate85.certs ++ Class16ForwardGate90.certs ++ Class16ForwardGate95.certs ++ Class16ForwardGate100.certs ++ Class16ForwardGate105.certs ++ Class16ForwardGate110.certs ++ Class16ForwardGate115.certs ++ Class16ForwardGate120.certs ++ Class16ForwardGate125.certs ++ Class16ForwardGate130.certs ++ Class16ForwardGate135.certs ++ Class16ForwardGate140.certs ++ Class16ForwardGate145.certs ++ Class16ForwardGate150.certs ++ Class16ForwardGate155.certs ++ Class16ForwardGate160.certs ++ Class16ForwardGate165.certs ++ Class16ForwardGate170.certs ++ Class16ForwardGate175.certs ++ Class16ForwardGate180.certs ++ Class16ForwardGate185.certs ++ Class16ForwardGate190.certs ++ Class16ForwardGate195.certs ++ Class16ForwardGate200.certs ++ Class16ForwardGate205.certs ++ Class16ForwardGate210.certs ++ Class16ForwardGate215.certs ++ Class16ForwardGate220.certs ++ Class16ForwardGate225.certs ++ Class16ForwardGate230.certs ++ Class16ForwardGate235.certs ++ Class16ForwardGate240.certs ++ Class16ForwardGate245.certs ++ Class16ForwardGate250.certs ++ Class16ForwardGate255.certs ++ Class16ForwardGate260.certs ++ Class16ForwardGate265.certs ++ Class16ForwardGate270.certs ++ Class16ForwardGate275.certs ++ Class16ForwardGate280.certs ++ Class16ForwardGate285.certs ++ Class16ForwardGate290.certs ++ Class16ForwardGate295.certs ++ Class16ForwardGate300.certs
theorem all_checked : allCerts.all (fun p=>checkForward g states ranks p.1 p.2)=true := by
  simp only [allCerts,List.all_append,Class16ForwardGate0.checked,Class16ForwardGate5.checked,Class16ForwardGate10.checked,Class16ForwardGate15.checked,Class16ForwardGate20.checked,Class16ForwardGate25.checked,Class16ForwardGate30.checked,Class16ForwardGate35.checked,Class16ForwardGate40.checked,Class16ForwardGate45.checked,Class16ForwardGate50.checked,Class16ForwardGate55.checked,Class16ForwardGate60.checked,Class16ForwardGate65.checked,Class16ForwardGate70.checked,Class16ForwardGate75.checked,Class16ForwardGate80.checked,Class16ForwardGate85.checked,Class16ForwardGate90.checked,Class16ForwardGate95.checked,Class16ForwardGate100.checked,Class16ForwardGate105.checked,Class16ForwardGate110.checked,Class16ForwardGate115.checked,Class16ForwardGate120.checked,Class16ForwardGate125.checked,Class16ForwardGate130.checked,Class16ForwardGate135.checked,Class16ForwardGate140.checked,Class16ForwardGate145.checked,Class16ForwardGate150.checked,Class16ForwardGate155.checked,Class16ForwardGate160.checked,Class16ForwardGate165.checked,Class16ForwardGate170.checked,Class16ForwardGate175.checked,Class16ForwardGate180.checked,Class16ForwardGate185.checked,Class16ForwardGate190.checked,Class16ForwardGate195.checked,Class16ForwardGate200.checked,Class16ForwardGate205.checked,Class16ForwardGate210.checked,Class16ForwardGate215.checked,Class16ForwardGate220.checked,Class16ForwardGate225.checked,Class16ForwardGate230.checked,Class16ForwardGate235.checked,Class16ForwardGate240.checked,Class16ForwardGate245.checked,Class16ForwardGate250.checked,Class16ForwardGate255.checked,Class16ForwardGate260.checked,Class16ForwardGate265.checked,Class16ForwardGate270.checked,Class16ForwardGate275.checked,Class16ForwardGate280.checked,Class16ForwardGate285.checked,Class16ForwardGate290.checked,Class16ForwardGate295.checked,Class16ForwardGate300.checked,Bool.and_self]
theorem all_indices : allCerts.map Prod.fst=List.finRange 305 := by decide +kernel
theorem forward_closed (i : Fin 305) (a : Col 14) (hl : Live (step g (states i) a)) :
    ∃ j, step g (states i) a=states j ∧ ranks i<ranks j := by
  have hm : i∈List.finRange 305 := by
    have hk : i.val<(List.finRange 305).length := by rw [List.length_finRange];exact i.isLt
    apply List.mem_iff_getElem.mpr
    refine ⟨i.val,hk,?_⟩
    apply Fin.ext
    simp
  rw [←all_indices] at hm
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
  have hc := List.all_eq_true.mp all_checked _ hp
  subst i
  exact forward_sound g states ranks p.1 p.2 hc a hl

theorem rank_bound : ∀ i : Fin 305,ranks i≤11 := by decide +kernel

theorem seed_eq : s4 1=states ⟨117,by decide⟩ := by
  funext i
  revert i
  decide +kernel

theorem no_back1 (x : Nat) (hx : x=6∨x=12) : ¬Back g (target x) (s4 1) := by
  intro h
  have hloop := stable_boundary_self g (phase x) (phase_values x hx) (phase_next x hx)
  have hl : Live (target x) := fun i=>stable_live _ _ (phase_values x hx i)
  obtain ⟨cs,hlen,hstack⟩ := back_live_stack g (s4 1) (target x) (stableCol (phase x) (phase_values x hx)) hloop hl h 12
  rw [seed_eq] at hstack
  have hb := rank_stack_bound g states ranks 11 rank_bound forward_closed ⟨117,by decide⟩ cs hstack
  omega
#print axioms all_checked
#print axioms all_indices
#print axioms forward_closed
#print axioms rank_bound
#print axioms seed_eq
#print axioms no_back1
end Fusion196.Class16ForwardComplete
