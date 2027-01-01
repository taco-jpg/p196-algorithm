import P196.Automata.FoldedTransducer.ExactGraph.TransducerDefs
import P196.DigitCarry.PeriodicForcing.Arithmetic

/-! Physical ordinary-column adapter to periodic forcing.
    Only low/high carry bits need be periodic; the pending digit
    is reconstructed from the preceding genuine transition. -/
namespace Fusion196.PeriodicCarryForcingPhysical
open Agent107.FoldedTransducer
open Fusion196.PeriodicCarryForcing
set_option autoImplicit false
set_option warningAsError true

private theorem lowDiv {s t : State} {q : Nat}
    (h : Transition s q t) : t.low = (q+s.low)/10 := by
  rcases h with ⟨_, _, _, _, h⟩
  rw [h]
  rfl

private theorem highDiv {s t : State} {q : Nat}
    (h : Transition s q t) : (q+t.high)/10 = s.high := by
  exact h.2.2.2.1

private theorem delayDigit {s t : State} {q : Nat}
    (h : Transition s q t) (hg : s.overflow ≠ 0) :
    t.delay.toNat = (q+t.high)%10 := by
  rcases h with ⟨_, _, _, _, h⟩
  have hd : t.delay = Int.ofNat ((q+t.high)%10) := by
    rw [h]
    simp only [nextState,hg,if_false]
  rw [hd,Int.ofNat_eq_coe,Int.toNat_ofNat]

private theorem liftLow {s t : State} {q : Nat}
    (h : Transition s q t) :
    (Int.ofNat ((q+s.low)%10)) =
      (Int.ofNat q)+(Int.ofNat s.low)-10*(Int.ofNat t.low) := by
  have hh : (q+s.low)%10 + 10*t.low = q+s.low := by
    rw [lowDiv h]
    exact Nat.mod_add_div _ _
  simp only [Int.ofNat_eq_coe,Int.natCast_add] at *
  omega

private theorem liftHigh {s t : State} {q : Nat}
    (h : Transition s q t) :
    (Int.ofNat ((q+t.high)%10)) =
      (Int.ofNat q)+(Int.ofNat t.high)-10*(Int.ofNat s.high) := by
  have hh : (q+t.high)%10 + 10*s.high = q+t.high := by
    rw [←highDiv h]
    exact Nat.mod_add_div _ _
  simp only [Int.ofNat_eq_coe,Int.natCast_add] at *
  omega

theorem flat_emit_int (s t : State) (q : Nat)
    (h : Transition s q t) (hf : s.overflow = 0) :
    Int.ofNat (emit s q t.high) =
      2*(Int.ofNat q)+(Int.ofNat s.low)+(Int.ofNat t.high)
        -10*((Int.ofNat t.low)+(Int.ofNat s.high)) := by
  have hl := liftLow h
  have hh := liftHigh h
  simp only [emit,hf,if_true,Int.ofNat_eq_coe,Int.natCast_add] at *
  omega

theorem grow_emit_inner_int (p s t : State) (qprev q : Nat)
    (hp : Transition p qprev s) (h : Transition s q t)
    (hgp : p.overflow ≠ 0) (hg : s.overflow ≠ 0) :
    Int.ofNat (emit s q t.high) =
      (Int.ofNat q)+(Int.ofNat qprev)+(Int.ofNat s.low)+(Int.ofNat s.high)
        -10*((Int.ofNat t.low)+(Int.ofNat p.high)) := by
  have hl := liftLow h
  have hh := liftHigh hp
  have hd := delayDigit hp hgp
  simp only [emit,hg,if_false,hd,Int.ofNat_eq_coe,Int.natCast_add] at *
  omega

theorem grow_emit_head_int (s t : State) (q : Nat)
    (h : Transition s q t) (hg : s = initial 1) :
    Int.ofNat (emit s q t.high) =
      (Int.ofNat q)+(Int.ofNat s.low)-10*(Int.ofNat t.low)+1 := by
  have hl := liftLow h
  have hz : s.overflow ≠ 0 := by rw [hg]; decide
  have hd : s.delay.toNat = 1 := by rw [hg]; decide
  simp only [emit,hz,if_false,hd,Int.ofNat_eq_coe,Int.natCast_add] at *
  omega

def forcing (p : Nat → Nat → State) (g : Nat → Bool) (t i : Nat) : Int :=
  if g t then
    if i=0 then Int.ofNat (p t i).low - 10 * Int.ofNat (p t (i+1)).low + 1
    else Int.ofNat (p t i).low + Int.ofNat (p t i).high -
          10 * (Int.ofNat (p t (i+1)).low + Int.ofNat (p t (i-1)).high)
  else Int.ofNat (p t i).low + Int.ofNat (p t (i+1)).high -
        10 * (Int.ofNat (p t (i+1)).low + Int.ofNat (p t i).high)

theorem physical_same_period
    (q : Nat → Nat → Nat) (p : Nat → Nat → State) (g : Nat → Bool) (P : Nat)
    (htr : ∀ t i, Transition (p t i) (q t i) (p t (i+1)))
    (hout : ∀ t i, q (t+1) i = emit (p t i) (q t i) (p t (i+1)).high)
    (hhead : ∀ t, p t 0 = initial (if g t then 1 else 0))
    (hov : ∀ t i, (p t i).overflow = if g t then 1 else 0)
    (hg : ∀ t, g (t+P) = g t)
    (hl : ∀ t i, (p (t+P) i).low = (p t i).low)
    (hh : ∀ t i, (p (t+P) i).high = (p t i).high)
    (hf : ∀ t, ∃ u : Nat, t ≤ u ∧ g u = false) :
    ∀ t i, q (t+P) i = q t i := by
  have hbound : ∀ t i, 0 ≤ Int.ofNat (q t i) ∧ Int.ofNat (q t i) ≤ 18 := by
    intro t i
    have hb := (htr t i).1
    simp only [Int.ofNat_eq_coe]
    omega
  have hfp : ∀ t i, forcing p g (t+P) i = forcing p g t i := by
    intro t i
    unfold forcing
    rw [hg t]
    simp only [hl,hh]
  have hstep : ∀ t i, Int.ofNat (q (t+1) i) =
      (if g t then Int.ofNat (q t i) +
        (if i=0 then 0 else Int.ofNat (q t (i-1)))
        else 2 * Int.ofNat (q t i)) + forcing p g t i := by
    intro t i
    rw [hout t i]
    cases hgt : g t
    · have ho := hov t i
      simp [hgt] at ho
      have h := flat_emit_int _ _ _ (htr t i) ho
      simp [forcing,hgt]
      simp only [Int.ofNat_eq_coe,Int.natCast_add] at *
      omega
    · by_cases hi : i=0
      · subst i
        have h0 := hhead t
        simp [hgt] at h0
        have h := grow_emit_head_int _ _ _ (htr t 0) h0
        simp [forcing,hgt]
        simp only [Nat.zero_add,Int.ofNat_eq_coe,Int.natCast_add] at *
        omega
      · have he : i-1+1=i := by omega
        have hp := htr t (i-1)
        rw [he] at hp
        have ho := hov t i
        have ho' := hov t (i-1)
        simp [hgt] at ho ho'
        have hg0 : (p t i).overflow ≠ 0 := by omega
        have hg1 : (p t (i-1)).overflow ≠ 0 := by omega
        have h := grow_emit_inner_int _ _ _ _ _ hp (htr t i) hg1 hg0
        simp [forcing,hgt,hi]
        simp only [Int.ofNat_eq_coe,Int.natCast_add] at *
        omega
  intro t i
  have hz := periodic_coefficients_of_forcing
    (fun t i => Int.ofNat (q t i)) (forcing p g) g P 18 hbound hg hfp hf hstep t i
  simp only [Int.ofNat_eq_coe] at hz
  omega

#print axioms Fusion196.PeriodicCarryForcingPhysical.flat_emit_int
#print axioms Fusion196.PeriodicCarryForcingPhysical.grow_emit_inner_int
#print axioms Fusion196.PeriodicCarryForcingPhysical.grow_emit_head_int
#print axioms Fusion196.PeriodicCarryForcingPhysical.physical_same_period
end Fusion196.PeriodicCarryForcingPhysical
