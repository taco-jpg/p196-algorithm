import P196.UniformSixRelaxationProbe.StationaryTripleCycle
import Lean.Elab.Tactic.Omega

/-! Exact projection of the original stationary three-column relation.
The fourth coefficient and preceding inlet are preserved as one joint
edge witness. A compressed edge does not prescribe their next values.
No recurrent-component or actual-cap realization assertion occurs here. -/
namespace UniformSixRelaxationProbe.StationaryTripleProjection

open StationaryTripleCycle

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private instance finiteExistsDecision {n : Nat} (P : Fin n → Prop)
    [DecidablePred P] : Decidable (∃ i : Fin n, P i) :=
  decidable_of_iff (∃ m : Nat, ∃ h : m<n, P ⟨m,h⟩)
    ⟨fun ⟨m,h,hp⟩ => ⟨⟨m,h⟩,hp⟩, fun ⟨⟨m,h⟩,hp⟩ => ⟨m,h,hp⟩⟩

structure Vertex where
  w : Nat
  z : Nat
  x : Nat
  b : Nat
deriving DecidableEq

def project (s : Row) : Vertex :=
  ⟨s.w, s.z, s.x, (s.v+s.inlet)/10⟩

def lowZ (s : Vertex) : Nat := (s.w+s.b)/10
def lowX (s : Vertex) : Nat := (s.z+lowZ s)/10
def highX (p : Phase) (s : Vertex) : Nat := (s.x+uniform p.val/10)/10
def highZ (p : Phase) (s : Vertex) : Nat := (s.z+highX p s)/10
def highW (p : Phase) (s : Vertex) : Nat := (s.w+highZ p s)/10

def ValidNode (p : Phase) (s : Vertex) : Prop :=
  s.w≤18 ∧ s.z≤18 ∧ s.x≤18 ∧ s.b≤1 ∧
  (uniform p.val+(s.x+lowX s)/10)%10+
    (if p.val%2=0 then (s.x+uniform p.val/10)%10
     else (uniform p.val+uniform p.val/10)%10)=uniform (p.val+1)

instance (p : Phase) (s : Vertex) : Decidable (ValidNode p s) := by
  unfold ValidNode
  infer_instance

def nextZ (p : Phase) (s : Vertex) : Nat :=
  (s.z+lowZ s)%10+
    (if p.val%2=0 then (s.w+highZ p s)%10 else (s.z+highX p s)%10)

def nextX (p : Phase) (s : Vertex) : Nat :=
  (s.x+lowX s)%10+
    (if p.val%2=0 then (s.z+highX p s)%10 else (s.x+uniform p.val/10)%10)

def oddW (p : Phase) (s : Vertex) : Nat :=
  (s.w+s.b)%10+(s.w+highZ p s)%10

def Edge (p : Phase) (s t : Vertex) : Prop :=
  ValidNode p s ∧ ValidNode (next p) t ∧
  t.z=nextZ p s ∧ t.x=nextX p s ∧
  (if p.val%2=0 then ∃ d : Fin 10, t.w=(s.w+s.b)%10+d.val
   else t.w=oddW p s)

instance (p : Phase) (s t : Vertex) : Decidable (Edge p s t) := by
  unfold Edge
  infer_instance

theorem valid_project (p : Phase) (s : Row) (h : Valid p s) :
    ValidNode p (project s) := by
  rcases h with ⟨hw,hz,hx,hv,hi,hboundary⟩
  refine ⟨hw,hz,hx,?_,hboundary⟩
  change (s.v+s.inlet)/10≤1
  omega

theorem valid_of_project (p : Phase) (s : Row)
    (h : ValidNode p (project s)) (hv : s.v≤18) (hi : s.inlet≤1) :
    Valid p s :=
  ⟨h.1,h.2.1,h.2.2.1,hv,hi,h.2.2.2.2⟩

/-- Every original edge uses the same fourth coefficient in both
the low quotient and the emitted high digit. -/
theorem step_project (p : Phase) (s t : Row) (h : Step p s t) :
    Edge p (project s) (project t) := by
  rcases h with ⟨hs,ht,hw,hz,hx⟩
  refine ⟨valid_project p s hs,valid_project (next p) t ht,hz,hx,?_⟩
  by_cases he : p.val%2=0
  · simp only [he,if_pos]
    refine ⟨⟨(s.v+highWCarry p s)%10,Nat.mod_lt _ (by decide)⟩,?_⟩
    simpa only [nextW,if_pos he] using hw
  · simp only [he,if_false]
    simpa only [nextW,if_neg he] using hw

/-- All ten emitted digits have a joint fourth-coefficient/inlet
witness for every binary low quotient and inward high carry. -/
theorem boundary_witness : ∀ b q : Fin 2, ∀ d : Fin 10,
    ∃ v : Fin 19, ∃ i : Fin 2,
      (v.val+i.val)/10=b.val ∧ (v.val+q.val)%10=d.val := by
  decide +kernel

theorem highW_bound (p : Phase) (s : Vertex) (h : ValidNode p s) :
    highW p s≤1 := by
  have hw := h.1
  have hzcap := h.2.1
  have hxcap := h.2.2.1
  have hu : uniform p.val≤18 := by
    have check : ∀ r : Phase, uniform r.val≤18 := by decide +kernel
    exact check p
  have hx : highX p s≤1 := by
    unfold highX
    omega
  have hz : highZ p s≤1 := by
    unfold highZ
    omega
  unfold highW
  omega

def lift (s : Vertex) (v i : Nat) : Row := ⟨s.w,s.z,s.x,v,i⟩

theorem project_lift (s : Vertex) (v i : Nat)
    (h : (v+i)/10=s.b) : project (lift s v i)=s := by
  cases s with
  | mk w z x b =>
    change Vertex.mk w z x ((v+i)/10)=Vertex.mk w z x b
    rw [h]

theorem valid_lift (p : Phase) (s : Vertex) (v i : Nat)
    (h : ValidNode p s) (hv : v≤18) (hi : i≤1)
    (hb : (v+i)/10=s.b) : Valid p (lift s v i) := by
  apply valid_of_project p (lift s v i) _ hv hi
  rw [project_lift s v i hb]
  exact h

/-- Every compressed valid vertex admits an original bounded row. -/
theorem node_lift (p : Phase) (s : Vertex) (h : ValidNode p s) :
    ∃ a : Row, project a=s ∧ Valid p a := by
  have hb := h.2.2.2.1
  have hv : 10*s.b≤18 := by omega
  have he : (10*s.b+0)/10=s.b := by omega
  exact ⟨lift s (10*s.b) 0,project_lift s _ _ he,
    valid_lift p s _ _ h hv (by decide) he⟩

/-- A compressed edge has an original joint witness. The source witness
is chosen for this edge, so no hidden temporal update is introduced. -/
theorem edge_lift (p : Phase) (s t : Vertex) (h : Edge p s t) :
    ∃ a b : Row, project a=s ∧ project b=t ∧ Step p a b := by
  rcases h with ⟨hs,ht,hz,hx,hw⟩
  obtain ⟨b,hbt,hbvalid⟩ := node_lift (next p) t ht
  by_cases he : p.val%2=0
  · simp only [he,if_pos] at hw
    obtain ⟨d,hd⟩ := hw
    obtain ⟨v,i,hvb,hvd⟩ := boundary_witness
      ⟨s.b,by have hb := hs.2.2.2.1; omega⟩
      ⟨highW p s,by have hq := highW_bound p s hs; omega⟩ d
    let a := lift s v.val i.val
    have hap : project a=s := project_lift s _ _ hvb
    have hav : Valid p a := valid_lift p s _ _ hs
      (by have hv := v.isLt; omega) (by have hi := i.isLt; omega) hvb
    refine ⟨a,b,hap,hbt,hav,hbvalid,?_,?_,?_⟩
    · have hbw : b.w=t.w := congrArg Vertex.w hbt
      change b.w=(a.w+lowWCarry a)%10+
        (if p.val%2=0 then (a.v+highWCarry p a)%10
         else (a.w+highZCarry p a)%10)
      rw [if_pos he]
      have hl : lowWCarry a=s.b := hvb
      have hh : highWCarry p a=highW p s := rfl
      change b.w=(s.w+lowWCarry a)%10+(v.val+highWCarry p a)%10
      rw [hl,hh,hvd,hbw]
      exact hd
    · have hbz : b.z=t.z := congrArg Vertex.z hbt
      have haz : StationaryTripleCycle.nextZ p a=nextZ p s := by
        change nextZ p (project a)=nextZ p s
        rw [hap]
      exact hbz.trans (hz.trans haz.symm)
    · have hbx : b.x=t.x := congrArg Vertex.x hbt
      have hax : StationaryTripleCycle.nextX p a=nextX p s := by
        change nextX p (project a)=nextX p s
        rw [hap]
      exact hbx.trans (hx.trans hax.symm)
  · simp only [he,if_false] at hw
    obtain ⟨a,hap,hav⟩ := node_lift p s hs
    refine ⟨a,b,hap,hbt,hav,hbvalid,?_,?_,?_⟩
    · have hbw : b.w=t.w := congrArg Vertex.w hbt
      have haw : StationaryTripleCycle.nextW p a=oddW p s := by
        simp only [StationaryTripleCycle.nextW,if_neg he]
        change oddW p (project a)=oddW p s
        rw [hap]
      exact hbw.trans (hw.trans haw.symm)
    · have hbz : b.z=t.z := congrArg Vertex.z hbt
      have haz : StationaryTripleCycle.nextZ p a=nextZ p s := by
        change nextZ p (project a)=nextZ p s
        rw [hap]
      exact hbz.trans (hz.trans haz.symm)
    · have hbx : b.x=t.x := congrArg Vertex.x hbt
      have hax : StationaryTripleCycle.nextX p a=nextX p s := by
        change nextX p (project a)=nextX p s
        rw [hap]
      exact hbx.trans (hx.trans hax.symm)

theorem edge_iff_lift (p : Phase) (s t : Vertex) :
    Edge p s t ↔ ∃ a b : Row, project a=s ∧ project b=t ∧ Step p a b := by
  constructor
  · exact edge_lift p s t
  · rintro ⟨a,b,ha,hb,h⟩
    have he := step_project p a b h
    rw [ha,hb] at he
    exact he

#print axioms valid_project
#print axioms valid_of_project
#print axioms step_project
#print axioms boundary_witness
#print axioms highW_bound
#print axioms project_lift
#print axioms valid_lift
#print axioms node_lift
#print axioms edge_lift
#print axioms edge_iff_lift

end UniformSixRelaxationProbe.StationaryTripleProjection
