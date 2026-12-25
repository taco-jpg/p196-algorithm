import P196.UniformSixRelaxationProbe.EvenFourSixEighteenPhysical

/-! The current saved Query18 eighteen-row observations.
Two overlapping accepted column specifications share the SAME A/L/H.
Source rows are 0..16; target row17 has no observed ports.
No hidden period, physical witness, or original196 attachment is assumed. -/
namespace UniformSixRelaxationProbe.Query18SharedStencil
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open FiniteNormalizedFieldReadouts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def Rules (A L H : Nat → Nat → Nat) : Prop :=
  EvenFourSixEighteenTurn.Rules A L H ∧
  EvenFourSixEighteenTurn.Rules
    (fun i d => A i (3+d)) (fun i d => L i (3+d))
    (fun i d => H i (3+d))

def coefficientTable : List (List Nat) := [[8,8,13],[16,12,6],[14,5,14],[10,10,9],[2,2,0],[4,2,0],[8,4,0],[12,4,7],[5,9,15],[15,5,5],[11,11,11],[4,4,4],[8,8,8],[16,16,12],[14,14,5],[10,10,15],[2,2,11],[4,4,6]]
def inletTable : List (List Nat) := [[0,1,0],[1,0,1],[0,1,0],[1,1,1],[0,0,0],[0,0,0],[0,0,0],[0,0,1],[1,1,0],[0,0,1],[1,1,0],[0,0,0],[0,0,1],[1,1,0],[1,0,1],[1,1,0],[0,1,1]]
def highTable : List (List Nat) := [[0,0,1],[1,1,0],[1,0,1],[1,1,1],[0,0,0],[0,0,0],[0,0,0],[1,0,0],[0,0,1],[1,0,0],[1,1,1],[0,0,0],[0,0,0],[1,1,1],[1,1,0],[1,1,1],[0,0,1]]

def Coefficients (A : Nat → Nat → Nat) : Prop :=
  ∀ i : Fin 18, ∀ d : Fin 3,
    A i.val (d.val+1)=(coefficientTable.getD i.val []).getD d.val 0
def LowPorts (L : Nat → Nat → Nat) : Prop :=
  ∀ i : Fin 17, ∀ d : Fin 3,
    L i.val (d.val+1)=(inletTable.getD i.val []).getD d.val 0
def HighPorts (H : Nat → Nat → Nat) : Prop :=
  ∀ i : Fin 17, ∀ d : Fin 3,
    H i.val (d.val+1)=(highTable.getD i.val []).getD d.val 0

private theorem high_cases (i : Fin 17) (d : Fin 3) :
    ((coefficientTable.getD i.val []).getD d.val 0≤8 ∧
      (highTable.getD i.val []).getD d.val 0=0) ∨
    (10≤(coefficientTable.getD i.val []).getD d.val 0 ∧
      (highTable.getD i.val []).getD d.val 0=1) ∨
    (i.val=3 ∧ d.val=2) ∨ (i.val=8 ∧ d.val=1) := by
  have checked : ∀ j : Fin 17, ∀ e : Fin 3,
      ((coefficientTable.getD j.val []).getD e.val 0≤8 ∧
        (highTable.getD j.val []).getD e.val 0=0) ∨
      (10≤(coefficientTable.getD j.val []).getD e.val 0 ∧
        (highTable.getD j.val []).getD e.val 0=1) ∨
      (j.val=3 ∧ e.val=2) ∨ (j.val=8 ∧ e.val=1) := by
    decide +kernel
  exact checked i d

/-- Every recorded source high follows from the coefficients alone.
No recorded low-port premise is needed for this implication. -/
theorem highs_forced (A L H : Nat → Nat → Nat) (r : Rules A L H)
    (values : Coefficients A) : HighPorts H := by
  intro i d
  have hi : i.val≤16 := by omega
  have ha : A i.val (d.val+1)=
      (coefficientTable.getD i.val []).getD d.val 0 :=
    values ⟨i.val,by omega⟩ d
  have hh : H i.val (d.val+1)=
      (A i.val (d.val+1)+H i.val d.val)/10 := by
    simpa only [Nat.add_sub_cancel] using
      r.1.high i.val hi (d.val+1) (by omega) (by omega)
  have hb := (r.1.bounds i.val hi d.val).2.2
  have hab := (r.1.bounds i.val hi (d.val+1)).1
  change H i.val (d.val+1)=(highTable.getD i.val []).getD d.val 0
  rcases high_cases i d with hsmall | hlarge | hfirst | hsecond
  · rw [hsmall.2]
    omega
  · rw [hlarge.2]
    omega
  · rcases hfirst with ⟨hi3,hd2⟩
    rw [hi3,hd2] at ha hh hb ⊢
    change A 3 3=9 at ha
    change H 3 3=(A 3 3+H 3 2)/10 at hh
    change H 3 3=1
    have hn : A 4 3=0 := by
      simpa [coefficientTable] using values ⟨4,by decide⟩ ⟨2,by decide⟩
    have hl := (r.1.bounds 3 (by decide) 3).2.1
    have he : A 4 3=(A 3 3+L 3 3)%10+(A 3 3+H 3 2)%10 :=
      r.1.odd 3 (by decide) (by decide) 3 (by decide) (by decide)
    rw [ha,hn] at he
    rw [ha] at hh
    omega
  · rcases hsecond with ⟨hi8,hd1⟩
    rw [hi8,hd1] at ha hh hb ⊢
    change A 8 2=9 at ha
    change H 8 2=(A 8 2+H 8 1)/10 at hh
    change H 8 2=0
    have hx : A 8 1=5 := by
      simpa [coefficientTable] using values ⟨8,by decide⟩ ⟨0,by decide⟩
    have hb0 := (r.1.bounds 8 (by decide) 0).2.2
    have hlow : H 8 1=(A 8 1+H 8 0)/10 :=
      r.1.high 8 (by decide) 1 (by decide) (by decide)
    have hz : H 8 1=0 := by
      rw [hx] at hlow
      omega
    rw [ha,hz] at hh
    omega

/-- The two specifications come from the same physical fields at c and c-3. -/
theorem fields_shared_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+17≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+17 → origin u+10≤c) :
    Rules (fun i d => Fields.column E (t+i) (c-d))
      (fun i d => Fields.inlet E (t+i) (c-d))
      (fun i d => Fields.high E (t+i) (c-d)) := by
  constructor
  · exact EvenFourSixEighteenTurn.fields_rules E h t c ht hc heven
      (by intro u hu hv; have := ho u hu hv; omega)
  · have r3 := EvenFourSixEighteenTurn.fields_rules E h t (c-3) ht
      (by omega) heven (by intro u hu hv; have := ho u hu hv; omega)
    simpa only [Nat.sub_sub] using r3

/-- Both overlapping specifications use one fixed normalization. -/
theorem fields_normalized_shared_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+17≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+17 → origin u+10≤c) :
    Rules
      (fun i d => normalizeCoefficient rotation (Fields.column E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.inlet E (t+i) (c-d)))
      (fun i d => normalizeInlet rotation (Fields.high E (t+i) (c-d))) := by
  constructor
  · exact EvenFourSixEighteenTurn.fields_normalized_rules E h rotation t c
      ht hc heven (by intro u hu hv; have := ho u hu hv; omega)
  · have r3 := EvenFourSixEighteenTurn.fields_normalized_rules E h rotation t
      (c-3) ht (by omega) heven
      (by intro u hu hv; have := ho u hu hv; omega)
    simpa only [Nat.sub_sub] using r3

#print axioms highs_forced
#print axioms fields_shared_rules
#print axioms fields_normalized_shared_rules
end UniformSixRelaxationProbe.Query18SharedStencil
