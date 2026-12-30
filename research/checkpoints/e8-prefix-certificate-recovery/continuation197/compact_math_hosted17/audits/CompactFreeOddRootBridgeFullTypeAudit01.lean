import CompactFreeOddRootBridge
open Rec0Rotation
set_option autoImplicit false
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

#check (CompactFreeOddRootBridge.compact_zero_first_five_flags_no_short_root_bridge :
  ∀ (C : List Nat) (hs : C.reverse = C) (hb : ∀ a ∈ C, a ≤ 18)
    (hl : 4 ≤ C.length) (hf : (compactRun 0 C 5).2 = true),
    ¬ W20Spatial.Link CompactFreeOddRootBridge.zeroDonorProfile
      (CompactFreeOddRootBridge.compactHeadColumn C) CompactFreeOddRootBridge.storedLoopRoot ∧
    ∀ (middle : W20Spatial.Profile) (second : W20Spatial.Column),
      ¬ (W20Spatial.Link CompactFreeOddRootBridge.zeroDonorProfile
        (CompactFreeOddRootBridge.compactHeadColumn C) middle ∧
        W20Spatial.Link middle second CompactFreeOddRootBridge.storedLoopRoot))

#print Rec0Rotation.CompactFreeOddRootBridge.compact_zero_first_five_flags_no_short_root_bridge
#print axioms Rec0Rotation.CompactFreeOddRootBridge.compact_zero_first_five_flags_no_short_root_bridge
