import P196.W20ScalarT240.Terminal55SevenForwardJoinAlgebra

namespace W20ScalarT240.Terminal57FiveHighWidthEight
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The actual width-seven scalar at phase56 fixes both suffix exits. -/
def row57 (base v u : Nat) : List Nat :=
  [8,9,5,10+v,
    Terminal55SevenSixth.fifth57 v u (scalarCarry (base+56)),
    Terminal55SevenSeventh.sixth57 u (scalar (base+56)) (scalarCarry (base+56)),
    scalar (base+57)]

def row58 (base v u : Nat) : List Nat :=
  (step 57 (row57 base v u) (scalarCarry (base+57))).take 7

def row59 (base v u : Nat) : List Nat :=
  (step 58 (row58 base v u) (scalarCarry (base+58))).take 7

/-- This is only the new physical-width projection. The accepted incoming
table and full forward restrictions are hypotheses, not recomputed gates. -/
private def PhysicalGate (base v : Nat) (u : Fin 19) : Prop :=
  u.val%2=(if base=160 then 1 else 0) →
  Terminal55SevenForwardJoin.Joint v u.val (scalar (base+56)) →
  (row58 base v u.val).getD 6 0=scalar (base+58) →
  (row59 base v u.val).getD 6 0=scalar (base+59) →
  Terminal57FiveHighSixthForward.Pairs ((row59 base v u.val).getD 4 0)
    (((row59 base v u.val).getD 5 0+scalarCarry (base+59))/10) →
  Terminal59EightSixth.Restrictions ((row59 base v u.val).getD 4 0)
    (((row59 base v u.val).getD 5 0+scalarCarry (base+59))/10)
    ((row59 base v u.val).getD 5 0) (scalarCarry (base+59)) → False

set_option synthInstance.maxSize 8192 in
private noncomputable instance (base v : Nat) (u : Fin 19) :
    Decidable (PhysicalGate base v u) := by
  unfold PhysicalGate Terminal55SevenForwardJoin.Joint
    Terminal57FiveHighSixthForward.Pairs Terminal59EightSixth.Restrictions
  infer_instance

private theorem zero_three : ∀ u : Fin 19, PhysicalGate 0 3 u := by
  decide +kernel

private theorem zero_seven : ∀ u : Fin 19, PhysicalGate 0 7 u := by
  decide +kernel

private theorem eighty_three : ∀ u : Fin 19, PhysicalGate 80 3 u := by
  decide +kernel

private theorem eighty_seven : ∀ u : Fin 19, PhysicalGate 80 7 u := by
  decide +kernel

private theorem one_sixty_three : ∀ u : Fin 19, PhysicalGate 160 3 u := by
  decide +kernel

private theorem one_sixty_seven : ∀ u : Fin 19, PhysicalGate 160 7 u := by
  decide +kernel

theorem physical_width_seven_excluded (base v : Nat) (u : Fin 19)
    (hb : base=0 ∨ base=80 ∨ base=160) (hv : v=3 ∨ v=7)
    (parity : u.val%2=(if base=160 then 1 else 0))
    (joint : Terminal55SevenForwardJoin.Joint v u.val (scalar (base+56)))
    (last58 : (row58 base v u.val).getD 6 0=scalar (base+58))
    (last59 : (row59 base v u.val).getD 6 0=scalar (base+59))
    (pair : Terminal57FiveHighSixthForward.Pairs ((row59 base v u.val).getD 4 0)
      (((row59 base v u.val).getD 5 0+scalarCarry (base+59))/10))
    (future : Terminal59EightSixth.Restrictions ((row59 base v u.val).getD 4 0)
      (((row59 base v u.val).getD 5 0+scalarCarry (base+59))/10)
      ((row59 base v u.val).getD 5 0) (scalarCarry (base+59))) : False := by
  rcases hb with rfl | rfl | rfl
  · rcases hv with rfl | rfl
    · exact zero_three u parity joint last58 last59 pair future
    · exact zero_seven u parity joint last58 last59 pair future
  · rcases hv with rfl | rfl
    · exact eighty_three u parity joint last58 last59 pair future
    · exact eighty_seven u parity joint last58 last59 pair future
  · rcases hv with rfl | rfl
    · exact one_sixty_three u parity joint last58 last59 pair future
    · exact one_sixty_seven u parity joint last58 last59 pair future

#print axioms physical_width_seven_excluded
end W20ScalarT240.Terminal57FiveHighWidthEight
