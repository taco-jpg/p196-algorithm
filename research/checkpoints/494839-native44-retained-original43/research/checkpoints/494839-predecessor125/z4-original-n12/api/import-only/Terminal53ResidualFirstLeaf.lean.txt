import P196.W20ScalarT240.CyclicPrefixPhysical

/-! One closed instance of the longer-horizon author's original (10,4)
certificate, used to localize kernel cost after the full and fixed-x
attempts. Original source238990d8ac619d25cf8e1be7ff3a5a845d982a34.
Both definitions below are byte-exact original copies. The checked claim
is the original coverB instance; it does not infer failure of the
sixteen-edge chain from the cover disjunction. No new census is run. -/
namespace W20ScalarT240.Outer53ResidualCover
open CyclicPrefixPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def residual : Nat → Nat → List (Nat × Nat)
  | 10, 0 => [(11,9),(11,10),(11,11),(11,12),(11,15),(11,16),(16,0),(16,1),(16,2),(16,4),(16,5),(16,6),(16,9)]
  | 10, 2 => [(11,13),(11,14),(11,17),(11,18),(12,2),(12,3),(12,4),(12,7),(12,8),(14,0),(14,1),(14,2),(14,5),(14,6),(16,3),(16,7),(16,8),(16,12),(16,13),(16,17),(16,18),(18,10),(18,11),(18,12),(18,15),(18,16)]
  | 10, 5 => [(1,10),(1,11),(1,12),(1,15),(1,16),(1,17),(6,0),(6,1),(6,2),(6,4),(6,6),(6,7)]
  | 10, 7 => [(1,9),(1,13),(1,14),(1,18),(2,3),(2,4),(2,7),(2,8),(2,9),(4,1),(4,2),(4,5),(4,6),(4,7),(6,3),(6,4),(6,8),(6,9),(6,13),(6,14),(6,17),(6,18),(8,11),(8,12),(8,15),(8,16),(8,17)]
  | 14, 10 => [(11,0),(11,1),(11,2),(11,5),(11,6),(15,9),(15,10),(15,11),(15,12),(15,14),(15,15),(15,16)]
  | 14, 12 => [(11,3),(11,4),(11,7),(11,8),(11,9),(11,12),(11,13),(11,17),(11,18),(13,10),(13,11),(13,12),(13,15),(13,16),(15,13),(15,17),(15,18),(16,2),(16,3),(16,7),(16,8),(18,0),(18,1),(18,2),(18,5),(18,6)]
  | 14, 15 => [(1,0),(1,1),(1,2),(1,6),(1,7),(5,9),(5,10),(5,11),(5,12),(5,14),(5,15),(5,16),(5,17)]
  | 14, 17 => [(1,3),(1,4),(1,8),(1,9),(1,13),(1,14),(1,17),(1,18),(3,11),(3,12),(3,15),(3,16),(3,17),(5,13),(5,14),(5,18),(6,3),(6,4),(6,7),(6,8),(6,9),(8,1),(8,2),(8,5),(8,6),(8,7)]
  | _, _ => []

def coverB (t y z x w : Nat) : Bool :=
  decide ((x,w) ∈ residual y z) ||
  !(cyclicPrefixChainB 16 t [12,y,z,x,w]) ||
  (List.range 19).all (fun v => !(cyclicPrefixChainB 20 t [12,y,z,x,w,v]))

theorem first_closed_leaf :
    coverB 53 10 4 0 0=true := by
  decide +kernel

#print axioms first_closed_leaf
end W20ScalarT240.Outer53ResidualCover
