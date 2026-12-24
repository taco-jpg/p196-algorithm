import Std

namespace P196Packet06InteriorEncoding
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def allowedThreeBits (a : Nat) : Bool :=
  (!(a.testBit 4)) && (!(a.testBit 2)) &&
  (!(a.testBit 0) || a.testBit 3) &&
  (!(a.testBit 1) || a.testBit 3) &&
  (!(a.testBit 3) || a.testBit 0 || a.testBit 1) &&
  (!(a.testBit 0) || !(a.testBit 1))

def eqFiveBits (a b : Nat) : Bool :=
  (List.range 5).all (fun k => decide (a.testBit k=b.testBit k))

theorem allowedThreeBits_exact : ∀ a : Fin 32,
    allowedThreeBits a.val = decide (a.val=0 ∨ a.val=9 ∨ a.val=10) := by
  decide +kernel

theorem eqFiveBits_exact : ∀ a b : Fin 32,
    eqFiveBits a.val b.val=decide (a.val=b.val) := by
  decide +kernel

theorem guardedAllowed_iff (a : Fin 32) (b d z : Nat) (hd : d≤18) :
    (∀ v : Fin 10, b=v.val → d=2*v.val → z=0 → allowedThreeBits a.val=true) ↔
      (d=2*b → z=0 → a.val=0 ∨ a.val=9 ∨ a.val=10) := by
  constructor
  · intro h he hz
    have hb : b<10 := by omega
    have ha := h ⟨b,hb⟩ rfl he hz
    simpa only [allowedThreeBits_exact,decide_eq_true_eq] using ha
  · intro h v hb he hz
    have he' : d=2*b := by simpa only [hb] using he
    have ha := h he' hz
    simpa only [allowedThreeBits_exact,decide_eq_true_eq] using ha

#print axioms allowedThreeBits_exact
#print axioms eqFiveBits_exact
#print axioms guardedAllowed_iff
end P196Packet06InteriorEncoding
