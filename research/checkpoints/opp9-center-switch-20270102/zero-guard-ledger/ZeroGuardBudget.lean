import Std

/-! Paired zero-guard budget arithmetic. The physical folded carry adapter
and existing original front results are cited in zero-guard-budget.md.
This module makes no contact/rebirth or all-time safety claim. -/
namespace Opp9SwitchZeroGuard
set_option autoImplicit false

theorem leftFlat (q l : Int)
    (hq : 1≤q ∧ q≤18) (hl : 0≤l ∧ l≤1) :
    let c := (q+l)/10
    0≤c ∧ c≤1 ∧
      (c=0 → 0<(q+l)%10+q%10) := by
  dsimp
  omega

theorem leftGrowth (q l : Int)
    (hq : 1≤q ∧ q≤18) (hl : 0≤l ∧ l≤1) :
    0 < (q+l)/10+q%10 := by omega

theorem rightFlat (q h : Int)
    (hq : 1≤q ∧ q≤18) (hh : 0≤h ∧ h≤1) :
    let c := (q+h)/10
    0≤c ∧ c≤1 ∧
      (c=0 → 0<q%10+(q+h)%10) := by
  dsimp
  omega

theorem rightGrowth (q h : Int)
    (hq : 1≤q ∧ q≤18) (hh : 0≤h ∧ h≤1) :
    0 < q%10+(q+h)/10 := by omega

theorem growthBudget (j a J A : Int)
    (hj : J=j+1) (ha : A=a) :
    A-J-1 = (a-j-1)-1 := by omega

theorem flatBudget (j a J A c d : Int)
    (hj : J=j+c) (ha : A=a-d) :
    A-J-1 = (a-j-1)-c-d := by omega

/-- While the same tracked interval remains separated, each clock charges
either one growth or the two actual flat edge carry bits. -/
theorem prefixBudget (L : Int) (B G E : Nat → Int)
    (hB : B 0=L) (hG : G 0=0) (hE : E 0=0)
    (hs : ∀ i, B (i+1)=B i-(G (i+1)-G i)-(E (i+1)-E i)) :
    ∀ t, B t+G t+E t=L := by
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    have h := hs t
    omega

theorem repeatedSwitchBound (L B E k : Int)
    (h : B+8*k+E=L) (hb : 0<B) (he : 0≤E) :
    8*k<L := by omega

#print axioms leftFlat
#print axioms leftGrowth
#print axioms rightFlat
#print axioms rightGrowth
#print axioms growthBudget
#print axioms flatBudget
#print axioms prefixBudget
#print axioms repeatedSwitchBound
end Opp9SwitchZeroGuard
