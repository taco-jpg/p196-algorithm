import CompactRootCapFramework
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFreeOddRootBridge
open Rec0Rotation.CompactRootCapFramework
set_option autoImplicit false
example (n k : Nat)
    (P : Nat → Time80 → Port) (X : Nat → Time80 → Nat)
    (hs : ShorterSafe n) (hk : 0<k) (hkn : k≤n)
    (hc : Core (P k)) (hp : Path n P X) :
    liftEighty (P n)≠zeroDonorProfile :=
  terminal_ne_of_shorter n k P X hs hk hkn hc hp
example (hstep : ∀ n, ShorterSafe n → ∀ p, Core p → Safe p n) :
    ∀ n p, Core p → Safe p n := core_safe_from_step hstep
#print axioms Rec0Rotation.CompactRootCapFramework.terminal_ne_of_shorter
#print axioms Rec0Rotation.CompactRootCapFramework.core_safe_from_step
