import P196.UniformSixRelaxationProbe.EvenSeventeenTwelveLowOneTurn

/-! An existential hidden-period-12 strip at the fixed depth of the coupled
Query22 stencil. Every row0..11 is a source row. The row11 update closes to
row0. This periodic boundary is an ADDITIONAL model assumption; physical
Fields do not supply it. A negative result cannot justify a physical cut.

Only A depths1..9, L depths1..8, and H depths0..8 are constrained. The local
laws use low depths1..7 and high/update depths1..8. A finite satisfying
assignment can be repeated by i%12 to produce an infinite-time fixed-depth
model. This is not a realization of an infinite spatial physical strip. -/
namespace UniformSixRelaxationProbe.Query22PeriodicTwelveRules

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def coefficientRows : List (List Nat) :=
  [[5,9,17],[15,7,8],[11,15,17],[8,14,8],
   [17,8,17],[16,16,12],[14,14,5],[10,10,9],
   [2,2,0],[4,2,0],[8,4,0],[12,4,8]]

def inletRows : List (List Nat) :=
  [[1,1,0],[0,0,1],[1,1,0],[1,0,0],
   [0,1,1],[1,1,0],[1,0,1],[1,1,1],
   [0,0,0],[0,0,0],[0,0,0],[0,0,1]]

/-- The three observed depths are ordered x,z,w. -/
def Values (A : Nat → Nat → Nat) : Prop :=
  ∀ i : Fin 12, ∀ d : Fin 3,
    A i.val (d.val+1)=(coefficientRows.getD i.val []).getD d.val 0

/-- All twelve inlet triples are observed, including row11=[0,0,1]. -/
def Inlets (L : Nat → Nat → Nat) : Prop :=
  ∀ i : Fin 12, ∀ d : Fin 3,
    L i.val (d.val+1)=(inletRows.getD i.val []).getD d.val 0

/-- Exactly312 bounded cells and276 cyclic law instances. No terminal row. -/
structure Rules (A L H : Nat → Nat → Nat) : Prop where
  coefficient_bounds : ∀ i, i≤11 → ∀ d, 1≤d → d≤9 → A i d≤18
  inlet_bounds : ∀ i, i≤11 → ∀ d, 1≤d → d≤8 → L i d≤1
  high_bounds : ∀ i, i≤11 → ∀ d, d≤8 → H i d≤1
  low : ∀ i, i≤11 → ∀ d, 1≤d → d≤7 →
    L i d=(A i (d+1)+L i (d+1))/10
  high : ∀ i, i≤11 → ∀ d, 1≤d → d≤8 →
    H i d=(A i d+H i (d-1))/10
  even : ∀ i, i≤11 → i%2=0 → ∀ d, 1≤d → d≤8 →
    A ((i+1)%12) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10
  odd : ∀ i, i≤11 → i%2=1 → ∀ d, 1≤d → d≤8 →
    A ((i+1)%12) d=(A i d+L i d)%10+(A i d+H i (d-1))%10

/-- All-time local laws at the SAME finite depth. No spatial extension. -/
structure InfiniteRules (A L H : Nat → Nat → Nat) : Prop where
  coefficient_bounds : ∀ i d, 1≤d → d≤9 → A i d≤18
  inlet_bounds : ∀ i d, 1≤d → d≤8 → L i d≤1
  high_bounds : ∀ i d, d≤8 → H i d≤1
  low : ∀ i d, 1≤d → d≤7 →
    L i d=(A i (d+1)+L i (d+1))/10
  high : ∀ i d, 1≤d → d≤8 →
    H i d=(A i d+H i (d-1))/10
  even : ∀ i, i%2=0 → ∀ d, 1≤d → d≤8 →
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10
  odd : ∀ i, i%2=1 → ∀ d, 1≤d → d≤8 →
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10

def InfiniteValues (A : Nat → Nat → Nat) : Prop :=
  ∀ i : Nat, ∀ d : Fin 3,
    A i (d.val+1)=(coefficientRows.getD (i%12) []).getD d.val 0

def InfiniteInlets (L : Nat → Nat → Nat) : Prop :=
  ∀ i : Nat, ∀ d : Fin 3,
    L i (d.val+1)=(inletRows.getD (i%12) []).getD d.val 0

def Periodic12 (F : Nat → Nat → Nat) : Prop :=
  ∀ i d, F (i+12) d=F i d

def repeat12 (F : Nat → Nat → Nat) (i d : Nat) : Nat :=
  F (i%12) d

theorem observed_shape : coefficientRows.length=12 ∧ inletRows.length=12 :=
  ⟨rfl,rfl⟩

theorem repeat12_agrees_row (F : Nat → Nat → Nat) (i : Fin 12) (d : Nat) :
    repeat12 F i.val d=F i.val d := by
  change F (i.val%12) d=F i.val d
  rw [Nat.mod_eq_of_lt i.isLt]

theorem repeat12_periodic (F : Nat → Nat → Nat) : Periodic12 (repeat12 F) := by
  intro i d
  change F ((i+12)%12) d=F (i%12) d
  have hm : (i+12)%12=i%12 := by omega
  rw [hm]

theorem repeated_rules (A L H : Nat → Nat → Nat) (r : Rules A L H) :
    InfiniteRules (repeat12 A) (repeat12 L) (repeat12 H) := by
  constructor
  · intro i d hd hd9
    exact r.coefficient_bounds (i%12) (by omega) d hd hd9
  · intro i d hd hd8
    exact r.inlet_bounds (i%12) (by omega) d hd hd8
  · intro i d hd8
    exact r.high_bounds (i%12) (by omega) d hd8
  · intro i d hd hd7
    exact r.low (i%12) (by omega) d hd hd7
  · intro i d hd hd8
    exact r.high (i%12) (by omega) d hd hd8
  · intro i he d hd hd8
    have hp : (i%12)%2=0 := by omega
    have hn : (i%12+1)%12=(i+1)%12 := by omega
    have hh := r.even (i%12) (by omega) hp d hd hd8
    change A ((i+1)%12) d=
      (A (i%12) d+L (i%12) d)%10+
        (A (i%12) (d+1)+H (i%12) d)%10
    simpa only [hn] using hh
  · intro i ho d hd hd8
    have hp : (i%12)%2=1 := by omega
    have hn : (i%12+1)%12=(i+1)%12 := by omega
    have hh := r.odd (i%12) (by omega) hp d hd hd8
    change A ((i+1)%12) d=
      (A (i%12) d+L (i%12) d)%10+
        (A (i%12) d+H (i%12) (d-1))%10
    simpa only [hn] using hh

theorem repeated_values (A : Nat → Nat → Nat) (h : Values A) :
    InfiniteValues (repeat12 A) := by
  intro i d
  exact h ⟨i%12,by omega⟩ d

theorem repeated_inlets (L : Nat → Nat → Nat) (h : Inlets L) :
    InfiniteInlets (repeat12 L) := by
  intro i d
  exact h ⟨i%12,by omega⟩ d

/-- A positive finite certificate supplies a periodic all-time model of
only these finite-depth laws. Physical realization is not a conclusion. -/
theorem infinite_model_of_finite (A L H : Nat → Nat → Nat)
    (r : Rules A L H) (hv : Values A) (hl : Inlets L) :
    ∃ A' L' H' : Nat → Nat → Nat,
      InfiniteRules A' L' H' ∧ InfiniteValues A' ∧ InfiniteInlets L' ∧
      Periodic12 A' ∧ Periodic12 L' ∧ Periodic12 H' := by
  exact ⟨repeat12 A,repeat12 L,repeat12 H,repeated_rules A L H r,
    repeated_values A hv,repeated_inlets L hl,
    repeat12_periodic A,repeat12_periodic L,repeat12_periodic H⟩

private theorem successor_wrap (A : Nat → Nat → Nat) (hp : Periodic12 A)
    (i : Nat) (hi : i≤11) (d : Nat) :
    A ((i+1)%12) d=A (i+1) d := by
  by_cases hlast : i=11
  · subst i
    change A 0 d=A 12 d
    exact (hp 0 d).symm
  · have hm : (i+1)%12=i+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm]

/-- Restriction of a period-12 model satisfies the finite cyclic laws.
The period hypothesis is essential and is retained explicitly. -/
theorem rules_of_periodic_model (A L H : Nat → Nat → Nat)
    (r : InfiniteRules A L H) (hp : Periodic12 A) : Rules A L H := by
  constructor
  · intro i _hi d hd hd9
    exact r.coefficient_bounds i d hd hd9
  · intro i _hi d hd hd8
    exact r.inlet_bounds i d hd hd8
  · intro i _hi d hd8
    exact r.high_bounds i d hd8
  · intro i _hi d hd hd7
    exact r.low i d hd hd7
  · intro i _hi d hd hd8
    exact r.high i d hd hd8
  · intro i hi he d hd hd8
    rw [successor_wrap A hp i hi d]
    exact r.even i he d hd hd8
  · intro i hi ho d hd hd8
    rw [successor_wrap A hp i hi d]
    exact r.odd i ho d hd hd8

end UniformSixRelaxationProbe.Query22PeriodicTwelveRules

#print axioms UniformSixRelaxationProbe.Query22PeriodicTwelveRules.observed_shape
#print axioms UniformSixRelaxationProbe.Query22PeriodicTwelveRules.repeat12_agrees_row
#print axioms UniformSixRelaxationProbe.Query22PeriodicTwelveRules.repeat12_periodic
#print axioms UniformSixRelaxationProbe.Query22PeriodicTwelveRules.repeated_rules
#print axioms UniformSixRelaxationProbe.Query22PeriodicTwelveRules.repeated_values
#print axioms UniformSixRelaxationProbe.Query22PeriodicTwelveRules.repeated_inlets
#print axioms UniformSixRelaxationProbe.Query22PeriodicTwelveRules.infinite_model_of_finite
#print axioms UniformSixRelaxationProbe.Query22PeriodicTwelveRules.rules_of_periodic_model
