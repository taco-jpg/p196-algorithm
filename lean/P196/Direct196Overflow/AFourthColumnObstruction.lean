import P196.Agent107FoldedTransducer.Agent107TransducerDefs

/-!
A local fourth-column obstruction for the complete-A cascade.
The first three nongrowth entering pairs are (1,0),(0,0),(0,0).
The third pair has high carry ZERO. Replacing it by (0,1) invalidates
the obstruction.

The contradiction already occurs at the third nongrowth transition.
The wrapper uses the original Agent107 Transition and emit definitions.
No actual ordinary clock or reachable-state census is asserted here;
the history consumer must supply these same entering states.
-/
namespace Direct196Overflow.AFourthColumnObstruction

set_option autoImplicit false
set_option Elab.async false

open Agent107.FoldedTransducer

/-- Explicit actual inlet equations suffice. An input at least2 makes the
first nongrowth output at least5 and the second at least10. The third
zero high carry requires the last coefficient below10. Even the inlet
bit bounds are unnecessary for this scalar implication. -/
theorem three_zero_high_stages_impossible
    (x y z a b c : Nat)
    (hx : 2 ≤ x)
    (hc1 : (x + a) / 10 = 0)
    (he1 : y = (x + 1) % 10 + (x + a) % 10)
    (hc2 : (y + b) / 10 = 0)
    (he2 : z = y % 10 + (y + b) % 10)
    (hc3 : (z + c) / 10 = 0) : False := by
  have hy : 5 ≤ y := by omega
  have hz : 10 ≤ z := by omega
  omega

/-- Four consecutive stages of one folded column cannot continue from
these entering states. Every emitted coefficient is exactly the next
stage's source, and each carry equation uses that stage's actual high
inlet. The overflowing stage emits at least2 from delay h+2. -/
theorem fourth_column_transitions_impossible
    (a h x y z : Nat) (r0 r1 r2 r3 : State)
    (ht0 : Transition ⟨1,0,h,Int.ofNat (h + 2),true⟩ a r0)
    (he0 : emit ⟨1,0,h,Int.ofNat (h + 2),true⟩ a r0.high = x)
    (ht1 : Transition ⟨0,1,0,-1,true⟩ x r1)
    (he1 : emit ⟨0,1,0,-1,true⟩ x r1.high = y)
    (ht2 : Transition ⟨0,0,0,-1,true⟩ y r2)
    (he2 : emit ⟨0,0,0,-1,true⟩ y r2.high = z)
    (ht3 : Transition ⟨0,0,0,-1,true⟩ z r3) : False := by
  have hc1 : (x + r1.high) / 10 = 0 := ht1.2.2.2.1
  have hc2 : (y + r2.high) / 10 = 0 := ht2.2.2.2.1
  have hc3 : (z + r3.high) / 10 = 0 := ht3.2.2.2.1
  have ho0 : x = a % 10 + (h + 2) := by
    simpa [emit] using he0.symm
  have hx : 2 ≤ x := by omega
  have ho1 : y = (x + 1) % 10 + (x + r1.high) % 10 := by
    simpa [emit] using he1.symm
  have ho2 : z = y % 10 + (y + r2.high) % 10 := by
    simpa [emit] using he2.symm
  exact three_zero_high_stages_impossible x y z
    r1.high r2.high r3.high hx hc1 ho1 hc2 ho2 hc3

#print axioms three_zero_high_stages_impossible
#print axioms fourth_column_transitions_impossible

end Direct196Overflow.AFourthColumnObstruction
