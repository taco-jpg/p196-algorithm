import P196.Direct196Overflow.AZeroAbsorbingPair

/-!
The exact follower11 local tails already enter the universal F/E trap.
This uses two ORIGINAL adjacent transitions of each SAME row. No saved
state table, finite-dead rank, binary-word scan, or minimum width is needed.
-/
namespace Direct196Overflow.AZeroElevenTrapEntrance
open Agent107.FoldedTransducer
open AZeroAbsorbingPair
set_option autoImplicit false
set_option Elab.async false

/-- F coefficients5,9 emit E coefficients5,15. If the second E emission
is11, the resulting SAME F/E ports are the absorbing pair. -/
theorem five_nine_five_fifteen_enters_trap
    (f0 f1 f2 e0 e1 e2 : State)
    (hfg : f0.overflow = 1) (heg : e0.overflow = 0)
    (hfl : f0.low ≤ 1) (hel : e0.low ≤ 1)
    (hf0 : Transition f0 5 f1) (hf1 : Transition f1 9 f2)
    (he0 : Transition e0 5 e1) (he1 : Transition e1 15 e2)
    (hfe0 : emit f0 5 f1.high = 5)
    (hfe1 : emit f1 9 f2.high = 15)
    (hed1 : emit e1 15 e2.high = 11) :
    Trapped f2 e2 := by
  have hfirst : 5 = (5 + f0.low) % 10 + f0.delay.toNat := by
    simpa only [emit,hfg,Nat.one_ne_zero,if_false] using hfe0.symm
  have hf0low : f0.low = 0 := by omega
  have hf1g : f1.overflow = 1 := by
    simpa only [nextState,hfg] using congrArg State.overflow hf0.2.2.2.2
  have hf1low : f1.low = 0 := by
    simpa only [nextState,hf0low,Nat.reduceAdd,Nat.reduceDiv]
      using congrArg State.low hf0.2.2.2.2
  have hf1delay : f1.delay.toNat = (5 + f1.high) % 10 := by
    have h := congrArg (fun s : State => s.delay.toNat) hf0.2.2.2.2
    simpa [nextState,hfg] using h
  have hsecond : 15 = 9 + f1.delay.toNat := by
    simpa only [emit,hf1g,Nat.one_ne_zero,if_false,hf1low,
      Nat.reduceAdd,Nat.reduceMod] using hfe1.symm
  have hb1 := hf0.2.2.1
  have hf1high : f1.high = 1 := by omega
  have hb2 := hf1.2.2.1
  have hc2 : (9 + f2.high) / 10 = 1 := hf1.2.2.2.1.trans hf1high
  have hf2high : f2.high = 1 := by omega
  have hf2g : f2.overflow = 1 := by
    simpa only [nextState,hf1g] using congrArg State.overflow hf1.2.2.2.2
  have hf2low : f2.low = 0 := by
    simpa only [nextState,hf1low,Nat.reduceAdd,Nat.reduceDiv]
      using congrArg State.low hf1.2.2.2.2
  have hf2delay : f2.delay.toNat = 0 := by
    have h := congrArg (fun s : State => s.delay.toNat) hf1.2.2.2.2
    simpa [nextState,hf1g,hf2high] using h
  have he1g : e1.overflow = 0 := by
    simpa only [nextState,heg] using congrArg State.overflow he0.2.2.2.2
  have he1low : e1.low = 0 := by
    have h := congrArg State.low he0.2.2.2.2
    change e1.low = (5 + e0.low) / 10 at h
    omega
  have hemit : 11 = 5 + (15 + e2.high) % 10 := by
    simpa only [emit,he1g,if_pos rfl,he1low,Nat.reduceAdd,Nat.reduceMod]
      using hed1.symm
  have heb := he1.2.2.1
  have he2high : e2.high = 1 := by omega
  have he2g : e2.overflow = 0 := by
    simpa only [nextState,he1g] using congrArg State.overflow he1.2.2.2.2
  have he2low : e2.low = 1 := by
    simpa only [nextState,he1low,Nat.reduceAdd,Nat.reduceDiv]
      using congrArg State.low he1.2.2.2.2
  exact ⟨hf2g,hf2low,hf2high,hf2delay,he2g,he2low,he2high⟩

#print axioms five_nine_five_fifteen_enters_trap
end Direct196Overflow.AZeroElevenTrapEntrance
