import Lean

/-! Finite arithmetic for the two actual neighbors of a zero interval.
The physical interpretation is proved separately in Front. This file alone
does not assert that an arbitrary sequence of incoming bits is realizable. -/
namespace X07AdaptiveZeros

def frontStep (g p d : Nat) : Nat :=
  if g=0 then
    if (p+d)/10=1 then 1 else (p+d)%10+p%10
  else p%10+(p+d)/10

def frontPotential (p : Nat) : Nat :=
  if p≤1 then 0 else if p≤3 then 1 else if p≤7 then 2 else 3

private theorem front_certificate : ∀ (g : Fin 2) (p : Fin 19) (d : Fin 2),
    frontStep g.val p.val d.val≤18 ∧
    4*(if g.val=0 then (p.val+d.val)/10 else 0)+
      frontPotential (frontStep g.val p.val d.val)≤
        frontPotential p.val+(1-g.val) := by decide

theorem front_step_bounded (g p d : Nat) (hg : g≤1) (hp : p≤18) (hd : d≤1) :
    frontStep g p d≤18 := by
  exact (front_certificate ⟨g,by omega⟩ ⟨p,by omega⟩ ⟨d,by omega⟩).1

theorem front_potential_step (g p d : Nat) (hg : g≤1) (hp : p≤18) (hd : d≤1) :
    4*(if g=0 then (p+d)/10 else 0)+frontPotential (frontStep g p d)≤
      frontPotential p+(1-g) := by
  exact (front_certificate ⟨g,by omega⟩ ⟨p,by omega⟩ ⟨d,by omega⟩).2

theorem front_potential_le_three (p : Nat) : frontPotential p≤3 := by
  unfold frontPotential
  split
  · omega
  · split
    · omega
    · split <;> omega

#print axioms front_step_bounded
#print axioms front_potential_step
#print axioms front_potential_le_three
end X07AdaptiveZeros
