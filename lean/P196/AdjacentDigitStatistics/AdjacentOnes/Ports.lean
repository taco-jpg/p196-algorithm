import P196.AdjacentDigitStatistics.AdjacentOnes.SixColumns

/-!
The source's position automaton stores only the three carry/digit ports.
The mismatch flag in the existing TStep is restored constructively, so the
obstruction applies to the original port graph as well as flagged TStep.
-/
namespace P196.PaperAdjacentOnes

open MultiCounterJunction

def rootPort (g : Bool) : Port := project (PaperRootRun.rootState g)

def updatedFlag (g : Bool) (s : Port) (x : Nat) (c e : Bool) : Bool :=
  e || decide ((x+s.low)%10 ≠ if g then s.digit else (x+bit c)%10)

theorem step_lift {g : Bool} {s o : Port} {x y : Nat} {c : Bool}
    (h : Step g s x c y o) (e : Bool) :
    TStep 10 (bit g) x y (s.state e) (o.state (updatedFlag g s x c e)) := by
  obtain ⟨hx,hy,hd,he,ho⟩ := h
  subst o
  refine ⟨bit c,by cases c <;> decide,hd,?_,?_⟩
  · cases g <;> simpa [bit,PaperTripleOnes.bit,nextCoeff,Port.state] using he
  · cases g <;> rfl

structure PortPrefix (p width : Nat) (g : Nat → Bool) where
  coefficient : Nat → Nat → Nat
  port : Nat → Nat → Port
  carry : Nat → Nat → Bool
  bounded : ∀ i, i < width → ∀ t, t ≤ p → coefficient i t ≤ 18
  closed : ∀ i, i < width → coefficient i p=coefficient i 0
  steps : ∀ i, i < width → ∀ t, t < p →
    Step (g t) (port i t) (coefficient i t) (carry i t)
      (coefficient i (t+1)) (port (i+1) t)
  canonical : ∀ t, t < p → port 0 t=rootPort (g t)

def PortPrefix.flag {p width : Nat} {g : Nat → Bool} (P : PortPrefix p width g) : Nat → Nat → Bool
  | 0,_ => false
  | i+1,t => updatedFlag (g t) (P.port i t) (P.coefficient i t) (P.carry i t) (P.flag i t)

/-- Every literal source port prefix lifts to the existing exact TStep
prefix, with no condition on the final mismatch flag. -/
def PortPrefix.toActual {p width : Nat} {g : Nat → Bool} (P : PortPrefix p width g) : Prefix p width g where
  coefficient := P.coefficient
  state := fun i t => (P.port i t).state (P.flag i t)
  bounded := P.bounded
  closed := P.closed
  steps := fun i hi t ht => step_lift (P.steps i hi t ht) (P.flag i t)
  canonical := by
    intro t ht
    rw [P.canonical t ht]
    cases h : g t <;> rfl

theorem no_six_port_columns {k width : Nat} (P : PortPrefix (5*k) width overflow)
    (hk : 0 < k) (hw : 6 ≤ width) : False := no_six_columns P.toActual hk hw

theorem root_step_of_port {g : Bool} {x y : Nat} {c : Bool} {o : Port}
    (h : Step g (rootPort g) x c y o) : PaperRootRun.RootStep 10 g x y := by
  have hl := step_lift h false
  refine ⟨o.state (updatedFlag g (rootPort g) x c false),?_⟩
  cases g <;> exact hl

/-- A genuine first spatial column supplies exactly the previously
formalized canonical-root relation. -/
theorem PortPrefix.root_column {p width : Nat} {g : Nat → Bool}
    (P : PortPrefix p width g) (hp : 0 < p) (hw : 1 ≤ width) :
    PaperRootRun.CanonicalRootColumn 10 p g (P.coefficient 0) := by
  refine ⟨hp,?_,P.closed 0 (by omega),?_⟩
  · intro t ht
    exact P.bounded 0 (by omega) t (by omega)
  · intro t ht
    have hs := P.steps 0 (by omega) t ht
    rw [P.canonical t ht] at hs
    exact root_step_of_port hs

end P196.PaperAdjacentOnes
