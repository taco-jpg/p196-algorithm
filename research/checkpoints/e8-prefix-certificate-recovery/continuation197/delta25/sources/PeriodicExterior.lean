import JoinSynth

namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

def periodicDonor : List Nat := frame 4 []

theorem outerMatch_mono {a b : Nat} {X Y : List Nat}
    (hab : a ≤ b) (hx : b ≤ X.length) (hy : b ≤ Y.length)
    (he : OuterMatch b X Y) : OuterMatch a X Y := by
  rcases he with ⟨ht,hd⟩
  constructor
  · have h := congrArg (List.take a) ht
    simpa only [List.take_take,Nat.min_eq_left hab] using h
  · have h := congrArg (List.drop (b-a)) hd
    simpa only [List.drop_drop,show X.length-b+(b-a)=X.length-a by omega,
      show Y.length-b+(b-a)=Y.length-a by omega] using h

instance (a : Nat) (X Y : List Nat) : Decidable (OuterMatch a X Y) :=
  inferInstanceAs (Decidable (X.take a = Y.take a ∧
    X.drop (X.length-a) = Y.drop (Y.length-a)))

theorem periodic_outer19 :
    ∀ k : Fin 10, OuterMatch (place (k.val+1) 8+19)
      (run periodicDonor 8) (frame (1+gain (k.val+1)) periodicDonor) := by
  decide +kernel

theorem periodic_outer_all {k u : Nat} (hk : k < 10) (hu : u ≤ 19) :
    OuterMatch (place (k+1) 8+u)
      (run periodicDonor 8) (frame (1+gain (k+1)) periodicDonor) := by
  apply outerMatch_mono (b := place (k+1) 8+19) (by omega)
  · rw [run_length,periodicDonor,frame_length]
    unfold place offset
    simp only [List.length_nil]
    omega
  · rw [frame_length,periodicDonor,frame_length]
    unfold place offset
    simp only [List.length_nil]
    omega
  · exact periodic_outer19 ⟨k,hk⟩

end Rec0Rotation
