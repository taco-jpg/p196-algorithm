import P196.OriginalMotifNineLongCapReturnedObstruction
open P196.OriginalMotifCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example
    (n p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (hinput : f 0 =
      (⟨[3,2], [9], 10 :: 1 :: 1 :: motifPower [0] n, none⟩ : Frame)) :
    False :=
  P196.OriginalMotifNineLongCapReturnedObstruction.long_cap_third_no_full_return n p hp f e hreturn hinput

example
    (n p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0)
    (hinput : f 0 =
      (⟨[6,4], [9], 10 :: 0 :: motifPower [0] (n + 1), some 0⟩ : Frame)) :
    False :=
  P196.OriginalMotifNineLongCapReturnedObstruction.long_cap_input_no_full_return n p hp f e hreturn hinput
#print axioms P196.OriginalMotifNineLongCapReturnedObstruction.long_cap_third_no_full_return
#print axioms P196.OriginalMotifNineLongCapReturnedObstruction.long_cap_input_no_full_return
