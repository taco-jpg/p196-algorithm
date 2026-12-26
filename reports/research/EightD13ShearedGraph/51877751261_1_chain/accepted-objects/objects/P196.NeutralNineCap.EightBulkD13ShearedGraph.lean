import P196.UniformSixRelaxationProbe.StationaryTripleProjection
import P196.N152CarrySeparation.NeutralRunInverse

/-!
SOURCE ONLY, UNCOMPILED.

This source distinguishes the original compressed D13 edge from a
one-cell shift of its actual target observation.  The shifted inlet is
the actual forward carry through the old first target coefficient.
The exact criterion below reuses the accepted Edge relation; it does
not replace its hidden witness by independently selected carries.

The two literal controls retain complete source/target scans, bounded
equal-width rows, displayed cropped windows, uniform-tail samples,
original actual Row steps, and validity of the shifted vertex.
They assert no MWEdge, Fields.Laws, supplied core index, full E8 bulk
decomposition, ReturningRightCaps, First228, or original196 Entry.
-/
namespace NeutralNineCap.EightBulkD13ShearedGraph

open UniformSixRelaxationProbe.StationaryTripleCycle
  (Phase Row phase next uniform Step)
open UniformSixRelaxationProbe.StationaryTripleProjection
open N152CarrySeparation (trace digits exitCarry)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- One actual target-cell shift, including its determined forward inlet.
The new fourth coefficient u is sampled from that same target row. -/
def shiftedTarget (t : Vertex) (u : Nat) : Vertex :=
  ⟨t.z,t.x,u,(t.w+t.b)/10⟩

/-- The complete compressed observation of one list and its forward scan. -/
def scanVertex (Q : List Nat) (li i : Nat) : Vertex :=
  ⟨Q.getD i 0,Q.getD (i+1) 0,Q.getD (i+2) 0,
    exitCarry (Q.take i) li⟩

/-- The corresponding original Row, retaining the previous coefficient
and its actual inlet.  The controls below use only positive indices. -/
def scanRow (Q : List Nat) (li i : Nat) : Row :=
  ⟨Q.getD i 0,Q.getD (i+1) 0,Q.getD (i+2) 0,
    Q.getD (i-1) 0,exitCarry (Q.take (i-1)) li⟩

/-- Exact same-source criterion for a shifted compressed edge.
At an odd phase every visible output is fixed, hence a four-cell
plateau is necessary. At an even phase only the first emitted digit
may vary through the original joint hidden witness. -/
theorem one_cell_shear_edge_iff (p : Phase) (s t : Vertex) (u : Nat)
    (h : Edge p s t)
    (hshift : ValidNode (next p) (shiftedTarget t u)) :
    Edge p s (shiftedTarget t u) ↔
      t.z=t.x ∧ t.x=u ∧
        (if p.val%2=0 then
          (s.w+s.b)%10≤t.z ∧ t.z<(s.w+s.b)%10+10
         else t.w=t.z) := by
  rcases h with ⟨hs,_ht,hz,hx,hw⟩
  constructor
  · intro he
    rcases he with ⟨_hs',_ht',hz',hx',hw'⟩
    change t.x=nextZ p s at hz'
    change u=nextX p s at hx'
    change (if p.val%2=0 then
        ∃ d : Fin 10, t.z=(s.w+s.b)%10+d.val
      else t.z=oddW p s) at hw'
    refine ⟨hz.trans hz'.symm,hx.trans hx'.symm,?_⟩
    by_cases hp : p.val%2=0
    · simp only [if_pos hp] at hw' ⊢
      obtain ⟨d,hd⟩ := hw'
      have hdlt := d.isLt
      constructor <;> omega
    · simp only [if_neg hp] at hw hw' ⊢
      exact hw.trans hw'.symm
  · rintro ⟨hzx,hxu,hw'⟩
    refine ⟨hs,hshift,?_,?_,?_⟩
    · change t.x=nextZ p s
      exact hzx.symm.trans hz
    · change u=nextX p s
      exact hxu.symm.trans hx
    · change (if p.val%2=0 then
          ∃ d : Fin 10, t.z=(s.w+s.b)%10+d.val
        else t.z=oddW p s)
      by_cases hp : p.val%2=0
      · simp only [if_pos hp] at hw' ⊢
        obtain ⟨hlo,hhi⟩ := hw'
        refine ⟨⟨t.z-(s.w+s.b)%10,by omega⟩,?_⟩
        change t.z=(s.w+s.b)%10+(t.z-(s.w+s.b)%10)
        omega
      · simp only [if_neg hp] at hw hw' ⊢
        exact hw'.symm.trans hw

def oddSource : List Nat := [0,0,1,2,4,4,4,0]
def oddTarget : List Nat := [0,2,4,8,8,8,0,0]

/-- A genuine local obstruction to moving-target Edge inference.
The fixed observation has its original actual Step. The shifted
observation is valid and has the same target's actual forward inlet,
yet no hidden-row witness can produce the shifted compressed edge.
This is a local control, not a complete physical return. -/
theorem odd_actual_scan_obstruction :
    (∀ a∈oddSource, a≤18) ∧
    (∀ a∈oddTarget, a≤18) ∧
    (oddSource.length=8 ∧ oddTarget.length=8 ∧
      trace oddSource 0=List.replicate 9 0 ∧
      trace oddSource.reverse 0=List.replicate 9 0 ∧
      trace oddTarget 0=List.replicate 9 0 ∧
      trace oddTarget.reverse 0=List.replicate 9 0 ∧
      oddTarget=(List.zipWith (·+·)
        (digits oddSource 0++[0])
        ((digits oddSource.reverse 0).reverse++[0])).drop 1 ∧
      oddSource.getD 5 0=uniform 1 ∧
      oddSource.getD 6 0=uniform 1 ∧
      oddTarget.getD 4 0=uniform 2 ∧
      oddTarget.getD 5 0=uniform 2 ∧
      ValidNode (phase 1) (scanVertex oddSource 0 2) ∧
      ValidNode (next (phase 1)) (scanVertex oddTarget 0 1) ∧
      ValidNode (next (phase 1)) (scanVertex oddTarget 0 2) ∧
      scanVertex oddTarget 0 2=
        shiftedTarget (scanVertex oddTarget 0 1) (uniform 2)) ∧
    Step (phase 1) (scanRow oddSource 0 2) (scanRow oddTarget 0 1) ∧
    Edge (phase 1) (scanVertex oddSource 0 2) (scanVertex oddTarget 0 1) ∧
    ¬Edge (phase 1) (scanVertex oddSource 0 2) (scanVertex oddTarget 0 2) ∧
    ¬∃ a b : Row,
      project a=scanVertex oddSource 0 2 ∧
      project b=scanVertex oddTarget 0 2 ∧ Step (phase 1) a b := by
  have hstep : Step (phase 1)
      (scanRow oddSource 0 2) (scanRow oddTarget 0 1) := by
    decide +kernel
  have hedge : Edge (phase 1)
      (scanVertex oddSource 0 2) (scanVertex oddTarget 0 1) :=
    step_project (phase 1) (scanRow oddSource 0 2)
      (scanRow oddTarget 0 1) hstep
  have hnot : ¬Edge (phase 1)
      (scanVertex oddSource 0 2) (scanVertex oddTarget 0 2) := by
    intro he
    have hz := he.2.2.1
    change (8 : Nat)=4 at hz
    omega
  refine ⟨?_,?_,?_,hstep,hedge,hnot,?_⟩
  · intro a ha
    simp only [oddSource,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with h|h|h|h|h|h|h|h <;> omega
  · intro a ha
    simp only [oddTarget,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with h|h|h|h|h|h|h|h <;> omega
  · decide +kernel
  · rintro ⟨a,b,ha,hb,hab⟩
    have he := step_project (phase 1) a b hab
    rw [ha,hb] at he
    exact hnot he

def evenSource : List Nat := [0,0,2,2,2,2,2,0]
def evenTarget : List Nat := [0,2,4,4,4,4,2,0]

/-- A weaker even-phase lift exists without four-cell equality.
The literal original Step uses the actual hidden coefficient zero.
The shifted Edge has a legitimate different hidden coefficient two;
the theorem identifies only the compressed projections of that lift,
and never identifies the auxiliary source with the physical source. -/
theorem even_actual_scan_lift :
    (∀ a∈evenSource, a≤18) ∧
    (∀ a∈evenTarget, a≤18) ∧
    (evenSource.length=8 ∧ evenTarget.length=8 ∧
      trace evenSource 0=List.replicate 9 0 ∧
      trace evenSource.reverse 0=List.replicate 9 0 ∧
      trace evenTarget 0=List.replicate 9 0 ∧
      trace evenTarget.reverse 0=List.replicate 9 0 ∧
      evenTarget=(List.zipWith (·+·)
        (digits evenSource 0++[0])
        (0::(digits evenSource.reverse 0).reverse)).drop 1 ∧
      evenSource.getD 5 0=uniform 0 ∧
      evenSource.getD 6 0=uniform 0 ∧
      evenTarget.getD 4 0=uniform 1 ∧
      evenTarget.getD 5 0=uniform 1 ∧
      ValidNode (phase 0) (scanVertex evenSource 0 2) ∧
      ValidNode (next (phase 0)) (scanVertex evenTarget 0 1) ∧
      ValidNode (next (phase 0)) (scanVertex evenTarget 0 2) ∧
      scanVertex evenTarget 0 2=
        shiftedTarget (scanVertex evenTarget 0 1) (uniform 1) ∧
      (scanVertex evenTarget 0 1).w≠(scanVertex evenTarget 0 2).w) ∧
    Step (phase 0) (scanRow evenSource 0 2) (scanRow evenTarget 0 1) ∧
    Edge (phase 0) (scanVertex evenSource 0 2) (scanVertex evenTarget 0 1) ∧
    Edge (phase 0) (scanVertex evenSource 0 2) (scanVertex evenTarget 0 2) ∧
    ∃ a b : Row,
      project a=scanVertex evenSource 0 2 ∧
      project b=scanVertex evenTarget 0 2 ∧ Step (phase 0) a b ∧
      a.v=2 ∧ (scanRow evenSource 0 2).v=0 := by
  have hstep : Step (phase 0)
      (scanRow evenSource 0 2) (scanRow evenTarget 0 1) := by
    decide +kernel
  have hedge : Edge (phase 0)
      (scanVertex evenSource 0 2) (scanVertex evenTarget 0 1) :=
    step_project (phase 0) (scanRow evenSource 0 2)
      (scanRow evenTarget 0 1) hstep
  have hlift : Step (phase 0)
      (lift (scanVertex evenSource 0 2) 2 0)
      (lift (scanVertex evenTarget 0 2) 0 0) := by
    decide +kernel
  have hshift : Edge (phase 0)
      (scanVertex evenSource 0 2) (scanVertex evenTarget 0 2) :=
    step_project (phase 0) (lift (scanVertex evenSource 0 2) 2 0)
      (lift (scanVertex evenTarget 0 2) 0 0) hlift
  refine ⟨?_,?_,?_,hstep,hedge,hshift,?_⟩
  · intro a ha
    simp only [evenSource,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with h|h|h|h|h|h|h|h <;> omega
  · intro a ha
    simp only [evenTarget,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with h|h|h|h|h|h|h|h <;> omega
  · decide +kernel
  · exact ⟨lift (scanVertex evenSource 0 2) 2 0,
      lift (scanVertex evenTarget 0 2) 0 0,rfl,rfl,hlift,rfl,rfl⟩

#print axioms one_cell_shear_edge_iff
#print axioms odd_actual_scan_obstruction
#print axioms even_actual_scan_lift

end NeutralNineCap.EightBulkD13ShearedGraph
