import P196.NeutralNineCap.TransparentStrip
import Lean.PrivateName

namespace NeutralNineCap.TransparentStripCycle
open Agent120.Neutral MovingWall.NineWire NeutralNineCap.TransparentFour
open NeutralNineCap.TransparentCycle NeutralNineCap.TransparentHeadCycle NeutralNineCap.TransparentStrip
set_option Elab.async false
set_option maxHeartbeats 4000000

macro "headCycleLengths" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.TransparentHeadCycle
    `NeutralNineCap.TransparentHeadCycle.all_lengths))

/-- The odd head is determined by the preceding even head in an actual return. -/
theorem cycle_odd_head (m : Nat) (Q : Nat → List Nat)
    (h : Cycle m Q) (hn : Q 0 ≠ []) (i : Nat) (hi : i<2*m) :
    (Q (2*i+1)).headD 0 = ((Q (2*i)).headD 0 + 1)%10+9 := by
  have hn0 : 0 < (Q 0).length := by
    cases E : Q 0 with
    | nil => exact False.elim (hn E)
    | cons a A => simp
  have l₀ := headCycleLengths m Q h (2*i) (by omega)
  have l₁ := headCycleLengths m Q h (2*i+1) (by omega)
  have H := h (2*i) (by omega)
  have e₀ : entryClock (2*i)=1 := by simp [entryClock,Nat.mul_mod]
  rw [e₀,Nat.mod_eq_of_lt (by omega : 2*i+1<4*m)] at H
  cases E₀ : Q (2*i) with
  | nil => simp [E₀] at l₀; omega
  | cons a A =>
    cases E₁ : Q (2*i+1) with
    | nil => simp [E₁] at l₁; omega
    | cons b B =>
      rw [E₀,E₁] at H
      have HH := congrArg (fun l : List Nat => l.headD 0) H.2.2.2.2
      simpa [wireNextRow,loDigits] using HH.symm

/-- A return whose root head is neutral nine descends to a return of
    width one smaller, with exactly the same period and actual port clock. -/
theorem strip_neutral_cycle (m : Nat) (Q : Nat → List Nat)
    (hm : 0<m) (h : Cycle m Q) (hr : (Q 0).headD 0=9) :
    Cycle m (fun t => (Q t).tail) := by
  have hn : Q 0 ≠ [] := by
    intro hh; simp [hh] at hr
  have he := (cycle_even_head_constant m Q hm h hn).2
  have ha (t : Nat) (ht : t<4*m) : (Q t).headD 0=9 := by
    by_cases hp : t%2=0
    · have ht' : t=2*(t/2) := by omega
      rw [ht',he (t/2) (by omega),hr]
    · have ht' : t=2*(t/2)+1 := by omega
      rw [ht',cycle_odd_head m Q h hn (t/2) (by omega),he (t/2) (by omega),hr]
  intro t ht
  have hp : 0<4*m := by omega
  have h₀ := ha t ht
  have h₁ := ha ((t+1)%(4*m)) (Nat.mod_lt _ hp)
  have H := h t ht
  cases E₀ : Q t with
  | nil => simp [E₀] at h₀
  | cons a A =>
    cases E₁ : Q ((t+1)%(4*m)) with
    | nil => simp [E₁] at h₁
    | cons b B =>
      simp [E₀] at h₀
      simp [E₁] at h₁
      subst a
      subst b
      rw [E₀,E₁] at H
      simpa [E₀,E₁] using strip_step _ _ A B H

#print axioms cycle_odd_head
#print axioms strip_neutral_cycle
end NeutralNineCap.TransparentStripCycle
