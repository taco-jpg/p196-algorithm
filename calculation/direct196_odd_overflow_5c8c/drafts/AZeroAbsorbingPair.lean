import P196.Direct196Overflow.Foundation
import P196.Agent107FoldedTransducer.Agent107TransducerOutput

/-!
A universal two-row obstruction using the ORIGINAL literal transducer.
The first row overflows into the second, whose growth is zero. The stated
ports trap both rows forever. Any finite physical carry meeting is impossible.
No binary-output, fixed-prefix, mask, or orbit premise is used.
-/
namespace Direct196Overflow.AZeroAbsorbingPair
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

def Trapped (f e : State) : Prop :=
  f.overflow = 1 ∧ f.low = 0 ∧ f.high = 1 ∧ f.delay.toNat = 0 ∧
  e.overflow = 0 ∧ e.low = 1 ∧ e.high = 1

/-- Each original coupled step has coefficients9,9 and second-row output0,
retaining the identical trapped ports. No outgoing state list is used. -/
theorem trapped_step (f e f' e' : State) (x y : Nat)
    (ht : Trapped f e)
    (hf : Transition f x f') (he : Transition e y e')
    (hfe : emit f x f'.high = y) :
    x = 9 ∧ y = 9 ∧ emit e y e'.high = 0 ∧ Trapped f' e' := by
  obtain ⟨hfg,hfl,hfh,hfd,heg,hel,heh⟩ := ht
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
  have hz : emit e y e'.high = 0 := by
    simp only [emit,heg,if_pos rfl,hel,hy9,hehigh,Nat.reduceAdd,
      Nat.reduceMod, Nat.add_zero]
  have hfg' : f'.overflow = 1 := by
    simpa only [nextState,hfg] using congrArg State.overflow hf.2.2.2.2
  have hfl' : f'.low = 0 := by
    simpa only [nextState,hfl,hx9,Nat.reduceAdd,Nat.reduceDiv]
      using congrArg State.low hf.2.2.2.2
  have hfd' : f'.delay.toNat = 0 := by
    have hd := congrArg (fun s : State => s.delay.toNat) hf.2.2.2.2
    simpa [nextState,hfg,hx9,hfhigh] using hd
  have heg' : e'.overflow = 0 := by
    simpa only [nextState,heg] using congrArg State.overflow he.2.2.2.2
  have hel' : e'.low = 1 := by
    simpa only [nextState,hel,hy9,Nat.reduceAdd,Nat.reduceDiv]
      using congrArg State.low he.2.2.2.2
  exact ⟨hx9,hy9,hz,hfg',hfl',hfhigh,hfd',heg',hel',hehigh⟩

/-- Persistence along any finite sequence of the same two original rows. -/
theorem trapped_path (f e : Nat → State) (x y : Nat → Nat) (n : Nat)
    (hstart : Trapped (f 0) (e 0))
    (hstep : ∀ i, i < n →
      Transition (f i) (x i) (f (i+1)) ∧
      Transition (e i) (y i) (e (i+1)) ∧
      emit (f i) (x i) (f (i+1)).high = y i) :
    Trapped (f n) (e n) := by
  have hall : ∀ k, k ≤ n → Trapped (f k) (e k) := by
    intro k
    induction k with
    | zero => intro _; exact hstart
    | succ k ih =>
        intro hk
        obtain ⟨hf,he,hfe⟩ := hstep k (by omega)
        exact (trapped_step (f k) (e k) (f (k+1)) (e (k+1))
          (x k) (y k) (ih (by omega)) hf he hfe).2.2.2
  exact hall n (Nat.le_refl n)

/-- In a physical window, the final low carry equals the initial far high
carry. That exact meeting contradicts the trapped pair for every length. -/
theorem no_finite_matching_path
    (f e : Nat → State) (x y : Nat → Nat) (n : Nat)
    (hstart : Trapped (f 0) (e 0))
    (hstep : ∀ i, i < n →
      Transition (f i) (x i) (f (i+1)) ∧
      Transition (e i) (y i) (e (i+1)) ∧
      emit (f i) (x i) (f (i+1)).high = y i)
    (hmeeting : (f n).low = (f 0).high) : False := by
  have hfinish := trapped_path f e x y n hstart hstep
  have hl : (f n).low = 0 := hfinish.2.1
  have hh : (f 0).high = 1 := hstart.2.2.1
  omega

#print axioms trapped_step
#print axioms trapped_path
#print axioms no_finite_matching_path
end Direct196Overflow.AZeroAbsorbingPair
