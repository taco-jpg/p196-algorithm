import P196.Agent107FoldedTransducer.Agent107TransducerDefs
import P196.Agent2OverflowFibers.Agent2OverflowActual
import P196.Agent124ForwardInvariant.A124W3Tree

/-!
The first three source coefficients of an odd overflowing complete-A
predecessor. The symbolic proof uses exactly the existing physical
Transition and emit definitions. The full-word adapter consumes the
literal Agent2 overflow fiber and its proved normalization formulas.
The three tree lookups use the existing4194-key forward invariant data;
no closure, target grammar, or carry interpreter is introduced.
-/
namespace Direct196Overflow.AOddSourcePrefix

set_option autoImplicit false
set_option Elab.async false

open Agent107.FoldedTransducer
open P196.Agent2.OverflowFibers

private theorem scalar_prefix
    (a b c e1 e2 e3 : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18) (hc : c ≤ 18)
    (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (he3 : e3 ≤ 1)
    (hcarry0 : (a + e1) / 10 = 1)
    (hcarry1 : (b + e2) / 10 = e1)
    (hcarry2 : (c + e3) / 10 = e2)
    (houtput0 : a % 10 + 1 = 7)
    (houtput1 : (b + a / 10) % 10 + (a + e1) % 10 = 7)
    (houtput2 : (c + (b + a / 10) / 10) % 10 +
      (b + e2) % 10 = 4) :
    [a,b,c] = [16,0,4] ∨ [a,b,c] = [16,0,13] ∨
      [a,b,c] = [16,9,13] := by
  have ha16 : a = 16 := by omega
  subst a
  have hcases1 : e1 = 0 ∨ e1 = 1 := by omega
  rcases hcases1 with rfl | rfl
  · have hb0 : b = 0 := by omega
    subst b
    have hcases2 : e2 = 0 ∨ e2 = 1 := by omega
    rcases hcases2 with rfl | rfl
    · have hc4 : c = 4 := by omega
      subst c
      exact Or.inl rfl
    · have hc13 : c = 13 := by omega
      subst c
      exact Or.inr (Or.inl rfl)
  · have hb9 : b = 9 := by omega
    subst b
    have he21 : e2 = 1 := by omega
    subst e2
    have hc13 : c = 13 := by omega
    subst c
    exact Or.inr (Or.inr rfl)

/-- Three coherent original physical steps emitting7,7,4 force these
three source triples. The fourth high inlet remains its actual bounded bit. -/
theorem three_transition_prefix
    (a b c : Nat) (s1 s2 s3 : State)
    (h0 : Transition (initial 1) a s1)
    (h1 : Transition s1 b s2)
    (h2 : Transition s2 c s3)
    (ho0 : emit (initial 1) a s1.high = 7)
    (ho1 : emit s1 b s2.high = 7)
    (ho2 : emit s2 c s3.high = 4) :
    [a,b,c] = [16,0,4] ∨ [a,b,c] = [16,0,13] ∨
      [a,b,c] = [16,9,13] := by
  have hv1 : s1.overflow = 1 := by
    simpa only [nextState, initial] using
      congrArg State.overflow h0.2.2.2.2
  have hl1 : s1.low = a / 10 := by
    simpa only [nextState, initial, Nat.add_zero] using
      congrArg State.low h0.2.2.2.2
  have hd1 : s1.delay = Int.ofNat ((a + s1.high) % 10) := by
    simpa [nextState, initial] using
      congrArg State.delay h0.2.2.2.2
  have hv2 : s2.overflow = 1 := by
    simpa only [nextState, hv1] using
      congrArg State.overflow h1.2.2.2.2
  have hl2 : s2.low = (b + a / 10) / 10 := by
    simpa only [nextState, hl1] using
      congrArg State.low h1.2.2.2.2
  have hd2 : s2.delay = Int.ofNat ((b + s2.high) % 10) := by
    simpa [nextState, hv1] using
      congrArg State.delay h1.2.2.2.2
  have hh0 : (a + s1.high) / 10 = 1 := by
    simpa only [initial] using h0.2.2.2.1
  have he0 : a % 10 + 1 = 7 := by
    simpa [emit, initial] using ho0
  have he1 : (b + a / 10) % 10 + (a + s1.high) % 10 = 7 := by
    simpa [emit, hv1, hl1, hd1] using ho1
  have he2 : (c + (b + a / 10) / 10) % 10 +
      (b + s2.high) % 10 = 4 := by
    simpa [emit, hv2, hl2, hd2] using ho2
  exact scalar_prefix a b c s1.high s2.high s3.high
    h0.1 h1.1 h2.1 h0.2.2.1 h1.2.2.1 h2.2.2.1
    hh0 h1.2.2.2.1 h2.2.2.2.1 he0 he1 he2

private theorem take_three_values (w : List Nat) (a b c : Nat)
    (ht : w.take 3 = [a,b,c]) :
    w[0]! = a ∧ w[1]! = b ∧ w[2]! = c := by
  cases w with
  | nil => simp at ht
  | cons x xs =>
      cases xs with
      | nil => simp at ht
      | cons y ys =>
          cases ys with
          | nil => simp at ht
          | cons z zs => simpa using ht

private theorem take_three_eq (w : List Nat) (hL : 3 ≤ w.length) :
    w.take 3 = [w[0]!,w[1]!,w[2]!] := by
  cases w with
  | nil => simp at hL
  | cons a xs =>
      cases xs with
      | nil => simp at hL
      | cons b ys =>
          cases ys with
          | nil => simp at hL
          | cons c zs => rfl

/-- The same literal full source and target are retained. At least three
source-half columns are present; no independent carry ports are assumed. -/
theorem actual_overflow_prefix
    (w target : List Nat) (k : Nat) (hk : 3 ≤ k)
    (hf : ActualOverflowFiber (2 * k + 1) target w)
    (ht : target.take 3 = [7,7,4]) :
    w.take 3 = [16,0,4] ∨ w.take 3 = [16,0,13] ∨
      w.take 3 = [16,9,13] := by
  rcases hf with ⟨hlen,hw,hcarry,hstep⟩
  have hL : 7 ≤ w.length := by omega
  have hbound : ∀ i, i < w.length → w[i]! ≤ 18 := by
    intro i hi
    rw [getElemBang_eq w i hi]
    exact hw.2.1 w[i] (List.getElem_mem hi)
  have hport : ∀ i, carryAt w 0 i ≤ 1 := by
    intro i
    exact carryAt_bound w 0 i (by decide) hw.2.1
  have hs0 : w[w.length - 1]! = w[0]! := by
    simpa only [Nat.sub_zero] using
      symmetric_getElemBang w hw.1 0 (by omega)
  have hs1 : w[w.length - 2]! = w[1]! := by
    simpa only [show w.length - 1 - 1 = w.length - 2 by omega] using
      symmetric_getElemBang w hw.1 1 (by omega)
  have hs2 : w[w.length - 3]! = w[2]! := by
    simpa only [show w.length - 1 - 2 = w.length - 3 by omega] using
      symmetric_getElemBang w hw.1 2 (by omega)
  have hh0 := carryAt_succ w 0 (w.length - 1) (by omega)
  rw [show w.length - 1 + 1 = w.length by omega, hcarry, hs0] at hh0
  have hh1 := carryAt_succ w 0 (w.length - 2) (by omega)
  rw [show w.length - 2 + 1 = w.length - 1 by omega, hs1] at hh1
  have hh2 := carryAt_succ w 0 (w.length - 3) (by omega)
  rw [show w.length - 3 + 1 = w.length - 2 by omega, hs2] at hh2
  have hl1 : carryAt w 0 1 = w[0]! / 10 := by
    simpa only [carryAt_zero, Nat.add_zero] using
      carryAt_succ w 0 0 (by omega)
  have hl2 : carryAt w 0 2 = (w[1]! + w[0]! / 10) / 10 := by
    simpa only [hl1] using carryAt_succ w 0 1 (by omega)
  have hv := take_three_values target 7 7 4 ht
  have ho0 := overflow_step_outer w (by omega) hcarry
  rw [hstep, hv.1] at ho0
  have ho1 := overflow_step_inner w 1 (by decide) (by omega) hcarry
  rw [hstep, hv.2.1, hl1, hs0] at ho1
  have ho2 := overflow_step_inner w 2 (by decide) (by omega) hcarry
  rw [hstep, hv.2.2, hl2, hs1] at ho2
  have hr := scalar_prefix w[0]! w[1]! w[2]!
    (carryAt w 0 (w.length - 1)) (carryAt w 0 (w.length - 2))
    (carryAt w 0 (w.length - 3))
    (hbound 0 (by omega)) (hbound 1 (by omega)) (hbound 2 (by omega))
    (hport (w.length - 1)) (hport (w.length - 2)) (hport (w.length - 3))
    hh0.symm hh1.symm hh2.symm ho0.symm ho1.symm ho2.symm
  simpa only [take_three_eq w (by omega)] using hr

/-- Exact codes in the existing base19 representation. -/
theorem source_prefix_codes :
    SevenColumn.Certificate.wordCode [16,0,4] = 12639 ∧
    SevenColumn.Certificate.wordCode [16,0,13] = 12648 ∧
    SevenColumn.Certificate.wordCode [16,9,13] = 12819 := by
  decide +kernel

theorem excluded_1604 :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [16,0,4]) = none := by
  decide +kernel

theorem excluded_16013 :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [16,0,13]) = none := by
  decide +kernel

theorem surviving_16913_lookup :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [16,9,13]) = some 0 := by
  decide +kernel

#print axioms three_transition_prefix
#print axioms actual_overflow_prefix
#print axioms source_prefix_codes
#print axioms excluded_1604
#print axioms excluded_16013
#print axioms surviving_16913_lookup

end Direct196Overflow.AOddSourcePrefix
