import P196.Direct196Overflow.AZeroAbsorbingHigh

/-!
The complementary original-State trap. An overflowing first row has
low1/high0/delay9 and its successor has high0. Both coefficients are forced
to9, preserving the mismatch until any finite physical carry meeting.
The successor growth, low carry and delay are unrestricted.
This separate source does not alter the frozen follower11 packet.
-/
namespace Direct196Overflow.AZeroAbsorbingLow
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

def LowTrapped (f e : State) : Prop :=
  f.overflow = 1 ∧ f.low = 1 ∧ f.high = 0 ∧
  f.delay.toNat = 9 ∧ e.high = 0

/-- The first emission is at least9, while the successor high0 quotient
bounds it by9. The same actual next ports then preserve the low trap. -/
theorem low_trapped_step (f e f' e' : State) (x y : Nat)
    (ht : LowTrapped f e)
    (hf : Transition f x f') (he : Transition e y e')
    (hfe : emit f x f'.high = y) :
    x = 9 ∧ y = 9 ∧ LowTrapped f' e' := by
  obtain ⟨hfg,hfl,hfh,hfd,heh⟩ := ht
  have hxb := hf.1
  have hfb := hf.2.2.1
  have heb := he.2.2.1
  have hfc : (x + f'.high) / 10 = 0 := hf.2.2.2.1.trans hfh
  have hec : (y + e'.high) / 10 = 0 := he.2.2.2.1.trans heh
  have hy : y = (x + 1) % 10 + 9 := by
    simpa only [emit,hfg,Nat.one_ne_zero,if_false,hfl,hfd]
      using hfe.symm
  have hy9 : y = 9 := by omega
  have hehigh : e'.high = 0 := by omega
  have hxmod : (x + 1) % 10 = 0 := by omega
  have hx9 : x = 9 := by omega
  have hfhigh : f'.high = 0 := by omega
  have hfg' : f'.overflow = 1 := by
    simpa only [nextState,hfg] using congrArg State.overflow hf.2.2.2.2
  have hfl' : f'.low = 1 := by
    simpa only [nextState,hfl,hx9,Nat.reduceAdd,Nat.reduceDiv]
      using congrArg State.low hf.2.2.2.2
  have hfd' : f'.delay.toNat = 9 := by
    have hd := congrArg (fun s : State => s.delay.toNat) hf.2.2.2.2
    simpa [nextState,hfg,hx9,hfhigh] using hd
  exact ⟨hx9,hy9,hfg',hfl',hfhigh,hfd',hehigh⟩

/-- Persistence along the same coupled original path. -/
theorem low_trapped_path (f e : Nat → State) (x y : Nat → Nat) (n : Nat)
    (hstart : LowTrapped (f 0) (e 0))
    (hstep : ∀ i, i < n →
      Transition (f i) (x i) (f (i+1)) ∧
      Transition (e i) (y i) (e (i+1)) ∧
      emit (f i) (x i) (f (i+1)).high = y i) :
    LowTrapped (f n) (e n) := by
  have hall : ∀ k, k ≤ n → LowTrapped (f k) (e k) := by
    intro k
    induction k with
    | zero => intro _; exact hstart
    | succ k ih =>
        intro hk
        obtain ⟨hf,he,hfe⟩ := hstep k (by omega)
        exact (low_trapped_step (f k) (e k) (f (k+1)) (e (k+1))
          (x k) (y k) (ih (by omega)) hf he hfe).2.2
  exact hall n (Nat.le_refl n)

/-- Final first-row low1 cannot meet its initial far high0, at any length. -/
theorem no_low_trapped_matching_path
    (f e : Nat → State) (x y : Nat → Nat) (n : Nat)
    (hstart : LowTrapped (f 0) (e 0))
    (hstep : ∀ i, i < n →
      Transition (f i) (x i) (f (i+1)) ∧
      Transition (e i) (y i) (e (i+1)) ∧
      emit (f i) (x i) (f (i+1)).high = y i)
    (hmeeting : (f n).low = (f 0).high) : False := by
  have hfinish := low_trapped_path f e x y n hstart hstep
  have hl : (f n).low = 1 := hfinish.2.1
  have hh : (f 0).high = 0 := hstart.2.2.1
  omega

#print axioms low_trapped_step
#print axioms low_trapped_path
#print axioms no_low_trapped_matching_path
end Direct196Overflow.AZeroAbsorbingLow
