import P196.Direct196Overflow.AZeroAbsorbingPair

/-!
A separate strengthening of the frozen absorbing-pair lemma.
Only the successor's high carry is needed. Its growth, low carry and delay
remain unrestricted. The original State, Transition and emit are unchanged.
This source is excluded from the frozen follower11 verification packet.
-/
namespace Direct196Overflow.AZeroAbsorbingHigh
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

def HighTrapped (f e : State) : Prop :=
  f.overflow = 1 ∧ f.low = 0 ∧ f.high = 1 ∧
  f.delay.toNat = 0 ∧ e.high = 1

/-- The successor's high quotient alone forces both coefficients to9.
No successor growth or low-carry condition is used. -/
theorem high_trapped_step (f e f' e' : State) (x y : Nat)
    (ht : HighTrapped f e)
    (hf : Transition f x f') (he : Transition e y e')
    (hfe : emit f x f'.high = y) :
    x = 9 ∧ y = 9 ∧ HighTrapped f' e' := by
  obtain ⟨hfg,hfl,hfh,hfd,heh⟩ := ht
  have hxb := hf.1
  have hfb := hf.2.2.1
  have heb := he.2.2.1
  have hfc : (x + f'.high) / 10 = 1 := hf.2.2.2.1.trans hfh
  have hec : (y + e'.high) / 10 = 1 := he.2.2.2.1.trans heh
  have hy : y = x % 10 := by
    simpa only [emit,hfg,Nat.one_ne_zero,if_false,hfl,hfd,Nat.add_zero]
      using hfe.symm
  have hym : y < 10 := by
    rw [hy]
    exact Nat.mod_lt _ (by decide)
  have hy9 : y = 9 := by omega
  have hehigh : e'.high = 1 := by omega
  have hx9 : x = 9 := by omega
  have hfhigh : f'.high = 1 := by omega
  have hfg' : f'.overflow = 1 := by
    simpa only [nextState,hfg] using congrArg State.overflow hf.2.2.2.2
  have hfl' : f'.low = 0 := by
    simpa only [nextState,hfl,hx9,Nat.reduceAdd,Nat.reduceDiv]
      using congrArg State.low hf.2.2.2.2
  have hfd' : f'.delay.toNat = 0 := by
    have hd := congrArg (fun s : State => s.delay.toNat) hf.2.2.2.2
    simpa [nextState,hfg,hx9,hfhigh] using hd
  exact ⟨hx9,hy9,hfg',hfl',hfhigh,hfd',hehigh⟩

/-- Persistence uses the same coupled original path for both rows. -/
theorem high_trapped_path (f e : Nat → State) (x y : Nat → Nat) (n : Nat)
    (hstart : HighTrapped (f 0) (e 0))
    (hstep : ∀ i, i < n →
      Transition (f i) (x i) (f (i+1)) ∧
      Transition (e i) (y i) (e (i+1)) ∧
      emit (f i) (x i) (f (i+1)).high = y i) :
    HighTrapped (f n) (e n) := by
  have hall : ∀ k, k ≤ n → HighTrapped (f k) (e k) := by
    intro k
    induction k with
    | zero => intro _; exact hstart
    | succ k ih =>
        intro hk
        obtain ⟨hf,he,hfe⟩ := hstep k (by omega)
        exact (high_trapped_step (f k) (e k) (f (k+1)) (e (k+1))
          (x k) (y k) (ih (by omega)) hf he hfe).2.2
  exact hall n (Nat.le_refl n)

/-- A finite actual carry meeting is impossible even when the successor
itself overflows. The zero-length case is retained explicitly. -/
theorem no_high_trapped_matching_path
    (f e : Nat → State) (x y : Nat → Nat) (n : Nat)
    (hstart : HighTrapped (f 0) (e 0))
    (hstep : ∀ i, i < n →
      Transition (f i) (x i) (f (i+1)) ∧
      Transition (e i) (y i) (e (i+1)) ∧
      emit (f i) (x i) (f (i+1)).high = y i)
    (hmeeting : (f n).low = (f 0).high) : False := by
  have hfinish := high_trapped_path f e x y n hstart hstep
  have hl : (f n).low = 0 := hfinish.2.1
  have hh : (f 0).high = 1 := hstart.2.2.1
  omega

#print axioms high_trapped_step
#print axioms high_trapped_path
#print axioms no_high_trapped_matching_path
end Direct196Overflow.AZeroAbsorbingHigh
