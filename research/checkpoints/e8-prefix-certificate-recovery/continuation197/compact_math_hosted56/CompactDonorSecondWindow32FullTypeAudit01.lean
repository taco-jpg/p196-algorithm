import CompactDonorSecondWindow32
open W20Spatial
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorSecondWindow32
set_option autoImplicit false

example (a b c : Fin 2) (y : Nat → Nat) (q : Nat → Port)
    (h32 : Step 0 ⟨1,0,2⟩ (y 32) (y 33) (q 32))
    (h33 : Step 1 ⟨1,0,0⟩ (y 33) (y 34) (q 33))
    (h34 : Step 2 ⟨0,a.val,1+a.val⟩ (y 34) (y 35) (q 34))
    (h35 : Step 3 ⟨0,0,0⟩ (y 35) (y 36) (q 35))
    (h36 : Step 0 ⟨1,b.val,9-b.val⟩ (y 36) (y 37) (q 36))
    (h37 : Step 1 ⟨1,1,0⟩ (y 37) (y 38) (q 37))
    (h38 : Step 2 ⟨0,c.val,6+c.val⟩ (y 38) (y 39) (q 38))
    (h39 : Step 3 ⟨1,1,0⟩ (y 39) (y 40) (q 39))
    (h40 : Step 0 ⟨0,0,0⟩ (y 40) (y 41) (q 40))
    (hhi : ∀ n, 32≤n → n≤40 → (q n).hi≤1)
    (hdelay : (q 40).delay≤9) :
    WindowData a.val b.val c.val y q :=
  Rec0Rotation.CompactDonorSecondWindow32.local_window a b c y q h32 h33 h34 h35 h36 h37 h38 h39 h40 hhi hdelay

#check @Rec0Rotation.CompactDonorSecondWindow32.local_window
#print axioms Rec0Rotation.CompactDonorSecondWindow32.local_window

example (p q : Profile) (y : Column)
    (h : Link p y q) (hq : ∀ i, Valid i.val (q i))
    (j : Epoch) (a b c : Fin 2)
    (hp : SourceWindow a.val b.val c.val (readProfile j p)) :
    WindowData a.val b.val c.val (readColumn j y) (readProfile j q) :=
  Rec0Rotation.CompactDonorSecondWindow32.link_window p q y h hq j a b c hp

#check @Rec0Rotation.CompactDonorSecondWindow32.link_window
#print axioms Rec0Rotation.CompactDonorSecondWindow32.link_window

example (p q r : Profile) (y z : Column)
    (h : Link p y q) (hnext : Link q z r)
    (j : Epoch) (a b c : Fin 2)
    (hp : SourceWindow a.val b.val c.val (readProfile j p)) :
    WindowData a.val b.val c.val (readColumn j y) (readProfile j q) :=
  Rec0Rotation.CompactDonorSecondWindow32.next_link_window p q r y z h hnext j a b c hp

#check @Rec0Rotation.CompactDonorSecondWindow32.next_link_window
#print axioms Rec0Rotation.CompactDonorSecondWindow32.next_link_window

