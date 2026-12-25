import P196.UniformSixRelaxationProbe.FinitePhysicalGraph

/-! A finite SAME-stream lift into a retained five-row history table.

The table-local completeness certificate, one represented entry, and actual
window/monitor admissibility are explicit inputs. No per-position product
coverage, hidden period, recurrent entry, or concrete saved-table closure is
assumed to follow from physical projection alone.

The finite table may retain the current saved parent IDs unchanged. Its
history field is their exact five-core-ID projection; its monitor field may
package every inherited prefix monitor. The monitor consumes the actual next
core ID once, while its admissibility test records whether that transition is
permitted. A reset is allowed only through the explicit Entry premise. -/

namespace UniformSixRelaxationProbe.FiniteRetainedHistoryFold

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

abbrev Word (bCount : Nat) := Fin 5 → Fin bCount

def lastIndex : Fin 5 := ⟨4, by decide⟩

def window {bCount : Nat} (a : Nat → Fin bCount) (j : Nat) : Word bCount :=
  fun i => a (j+i.val)

def shift {bCount : Nat} (w : Word bCount) (a : Fin bCount) : Word bCount :=
  fun i => if hi : i.val<4 then w ⟨i.val+1, by omega⟩ else a

/-- The exact monitor fold after consuming the first n actual core IDs. -/
def scan {bCount qCount : Nat}
    (delta : Fin qCount → Fin bCount → Fin qCount)
    (seed : Fin qCount) (a : Nat → Fin bCount) (n : Nat) : Fin qCount :=
  Nat.rec seed (fun j state => delta state (a j)) n

structure Table (bCount qCount : Nat) where
  count : Nat
  history : Fin count → Word bCount
  monitor : Fin count → Fin qCount
  edge : Fin count → Fin count → Bool

/-- The source history, actual next base edge, and both rejection tests use
one common next core ID. There is no independent replacement of a carry. -/
def Ready {bCount qCount : Nat}
    (D : Table bCount qCount)
    (baseEdge : Fin bCount → Fin bCount → Prop)
    (windowOK : Word bCount → Fin bCount → Prop)
    (monitorOK : Fin qCount → Fin bCount → Prop)
    (u : Fin D.count) (a : Fin bCount) : Prop :=
  baseEdge (D.history u lastIndex) a ∧
    windowOK (D.history u) a ∧ monitorOK (D.monitor u) a

def NextData {bCount qCount : Nat}
    (D : Table bCount qCount)
    (delta : Fin qCount → Fin bCount → Fin qCount)
    (u v : Fin D.count) (a : Fin bCount) : Prop :=
  D.edge u v=true ∧
    D.history v=shift (D.history u) a ∧
    D.monitor v=delta (D.monitor u) a

/-- A local certificate over the finite table ID and next finite core ID.
When the supplied relations are decidable, these are finite obligations.
This module does not claim this certificate for any saved data table. -/
def SuccessorComplete {bCount qCount : Nat}
    (D : Table bCount qCount)
    (baseEdge : Fin bCount → Fin bCount → Prop)
    (windowOK : Word bCount → Fin bCount → Prop)
    (monitorOK : Fin qCount → Fin bCount → Prop)
    (delta : Fin qCount → Fin bCount → Fin qCount) : Prop :=
  ∀ u a, Ready D baseEdge windowOK monitorOK u a →
    ∃ v, NextData D delta u v a

/-- The first five source observations and the monitor obtained from an
allowed reset must be represented by ONE retained table ID. -/
def Entry {bCount qCount : Nat}
    (D : Table bCount qCount)
    (delta : Fin qCount → Fin bCount → Fin qCount)
    (allowedReset : Fin qCount → Prop)
    (seed : Fin qCount) (a : Nat → Fin bCount) : Prop :=
  allowedReset seed ∧ ∃ u,
    D.history u=window a 0 ∧ D.monitor u=scan delta seed a 5

/-- ONE ID stream preserves all rolling histories, the exact monitor fold,
and every retained adjacency. Only positions 0..n and edges 0..n-1 matter. -/
def Lifted {bCount qCount : Nat}
    (D : Table bCount qCount)
    (delta : Fin qCount → Fin bCount → Fin qCount)
    (seed : Fin qCount) (a : Nat → Fin bCount) (n : Nat)
    (f : Nat → Fin D.count) : Prop :=
  (∀ j, j≤n →
    D.history (f j)=window a j ∧
    D.monitor (f j)=scan delta seed a (j+5)) ∧
  (∀ j, j<n → D.edge (f j) (f (j+1))=true)

private theorem shift_window {bCount : Nat}
    (a : Nat → Fin bCount) (j : Nat) :
    shift (window a j) (a (j+5))=window a (j+1) := by
  funext i
  by_cases hi : i.val<4
  · simp only [shift, window, dif_pos hi]
    exact congrArg a (by omega)
  · have hlast : i.val=4 := by omega
    simp only [shift, window, dif_neg hi]
    exact congrArg a (by omega)

private theorem scan_after_shift {bCount qCount : Nat}
    (delta : Fin qCount → Fin bCount → Fin qCount)
    (seed : Fin qCount) (a : Nat → Fin bCount) (j : Nat) :
    delta (scan delta seed a (j+5)) (a (j+5)) =
      scan delta seed a (j+1+5) := by
  have hi : j+1+5=(j+5)+1 := by omega
  rw [hi]
  rfl

/-- Local successor completeness and ONE entry construct the whole finite
lift. Pointwise product coverage is a conclusion, not a separate premise. -/
theorem finite_history_fold {bCount qCount : Nat}
    (D : Table bCount qCount)
    (baseEdge : Fin bCount → Fin bCount → Prop)
    (windowOK : Word bCount → Fin bCount → Prop)
    (monitorOK : Fin qCount → Fin bCount → Prop)
    (delta : Fin qCount → Fin bCount → Fin qCount)
    (allowedReset : Fin qCount → Prop)
    (seed : Fin qCount) (a : Nat → Fin bCount) (n : Nat)
    (complete : SuccessorComplete D baseEdge windowOK monitorOK delta)
    (entry : Entry D delta allowedReset seed a)
    (base : ∀ j, j<n → baseEdge (a (j+4)) (a (j+5)))
    (windows : ∀ j, j<n → windowOK (window a j) (a (j+5)))
    (monitors : ∀ j, j<n →
      monitorOK (scan delta seed a (j+5)) (a (j+5))) :
    ∃ f : Nat → Fin D.count, Lifted D delta seed a n f := by
  rcases entry with ⟨_hreset,u0,hu0,hq0⟩
  have hchoice : ∀ (u : Fin D.count) (a' : Fin bCount),
      ∃ v, Ready D baseEdge windowOK monitorOK u a' →
        NextData D delta u v a' := by
    intro u a'
    letI : Decidable (Ready D baseEdge windowOK monitorOK u a') :=
      Classical.propDecidable _
    by_cases hr : Ready D baseEdge windowOK monitorOK u a'
    · obtain ⟨v,hv⟩ := complete u a' hr
      exact ⟨v,fun _ => hv⟩
    · exact ⟨u,fun hbad => False.elim (hr hbad)⟩
  let nextNode : Fin D.count → Fin bCount → Fin D.count :=
    fun u a' => Classical.choose (hchoice u a')
  have nextNode_spec (u : Fin D.count) (a' : Fin bCount)
      (hr : Ready D baseEdge windowOK monitorOK u a') :
      NextData D delta u (nextNode u a') a' :=
    Classical.choose_spec (hchoice u a') hr
  let f : Nat → Fin D.count :=
    fun j => Nat.rec u0 (fun k u => nextNode u (a (k+5))) j
  have fsucc (j : Nat) : f (j+1)=nextNode (f j) (a (j+5)) := rfl
  have one_step (j : Nat) (hj : j<n)
      (hh : D.history (f j)=window a j)
      (hq : D.monitor (f j)=scan delta seed a (j+5)) :
      D.edge (f j) (f (j+1))=true ∧
        D.history (f (j+1))=window a (j+1) ∧
        D.monitor (f (j+1))=scan delta seed a (j+1+5) := by
    have hr : Ready D baseEdge windowOK monitorOK (f j) (a (j+5)) := by
      unfold Ready
      rw [hh,hq]
      exact ⟨base j hj,windows j hj,monitors j hj⟩
    have hn := nextNode_spec (f j) (a (j+5)) hr
    rw [fsucc j]
    refine ⟨hn.1,?_,?_⟩
    · calc
        D.history (nextNode (f j) (a (j+5))) =
            shift (D.history (f j)) (a (j+5)) := hn.2.1
        _ = shift (window a j) (a (j+5)) := by rw [hh]
        _ = window a (j+1) := shift_window a j
    · calc
        D.monitor (nextNode (f j) (a (j+5))) =
            delta (D.monitor (f j)) (a (j+5)) := hn.2.2
        _ = delta (scan delta seed a (j+5)) (a (j+5)) := by rw [hq]
        _ = scan delta seed a (j+1+5) := scan_after_shift delta seed a j
  have track : ∀ j, j≤n →
      D.history (f j)=window a j ∧
      D.monitor (f j)=scan delta seed a (j+5) := by
    intro j
    induction j with
    | zero =>
      intro _hj
      change D.history u0=window a 0 ∧ D.monitor u0=scan delta seed a 5
      exact ⟨hu0,hq0⟩
    | succ j ih =>
      intro hj
      obtain ⟨hh,hq⟩ := ih (by omega)
      exact (one_step j (by omega) hh hq).2
  refine ⟨f,track,?_⟩
  intro j hj
  obtain ⟨hh,hq⟩ := track j (by omega)
  exact (one_step j hj hh hq).1

/-- Exact individual history entries, useful for binding the saved parent
ID's five-row projection without changing any observed source field. -/
theorem lifted_history_value {bCount qCount : Nat}
    (D : Table bCount qCount)
    (delta : Fin qCount → Fin bCount → Fin qCount)
    (seed : Fin qCount) (a : Nat → Fin bCount) (n : Nat)
    (f : Nat → Fin D.count) (hf : Lifted D delta seed a n f)
    (j : Nat) (hj : j≤n) (i : Fin 5) :
    D.history (f j) i=a (j+i.val) := by
  exact congrArg (fun w : Word bCount => w i) (hf.1 j hj).1

/-- This is the existing complete computed graph relation on the supplied
core codes; a retained core/table embedding is not silently constructed. -/
def DecodedEdge {bCount : Nat} (code : Fin bCount → Nat)
    (u v : Fin bCount) : Prop :=
  ∃ out : List Nat,
    StationaryGraphCertificate.computedRow (code u)=some out ∧ code v∈out

/-- Actual field projection supplies the base edges. The caller still
supplies the exact core IDs, ONE allowed-reset entry, local table
completeness, and the physical window/monitor admissibility.

There are n+1 product positions with five observations each. Thus actual
rows s..s+n+4 are source observations; the additional right boundary row
s+n+5 verifies the final observation's Valid and may equal T. -/
theorem fields_finite_history_fold {bCount qCount M T : Nat}
    (D : Table bCount qCount) (code : Fin bCount → Nat)
    (windowOK : Word bCount → Fin bCount → Prop)
    (monitorOK : Fin qCount → Fin bCount → Prop)
    (delta : Fin qCount → Fin bCount → Fin qCount)
    (allowedReset : Fin qCount → Prop)
    (seed : Fin qCount) (a : Nat → Fin bCount) (n : Nat)
    (complete : SuccessorComplete D (DecodedEdge code) windowOK monitorOK delta)
    (entry : Entry D delta allowedReset seed a)
    (windows : ∀ j, j<n → windowOK (window a j) (a (j+5)))
    (monitors : ∀ j, j<n →
      monitorOK (scan delta seed a (j+5)) (a (j+5)))
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (s K : Nat)
    (ht : s+n+5≤T) (hK : K+5<M)
    (ho : ∀ j, j≤n+5 → origin (s+j)+1≤K)
    (hu : ∀ j, j≤n+4 →
      Fields.column E (s+j) (K+3)=StationaryTripleCycle.uniform (s+j) ∧
      Fields.column E (s+j) (K+4)=StationaryTripleCycle.uniform (s+j))
    (huN : Fields.column E (s+n+5) (K+3)=StationaryTripleCycle.uniform (s+n+5))
    (core : ∀ j, j≤n+4 →
      code (a j)=FinitePhysicalGraph.encodedRow E (s+j) K) :
    ∃ f : Nat → Fin D.count,
      Lifted D delta seed a n f ∧
      ∀ j, j≤n → ∀ i : Fin 5,
        code (D.history (f j) i)=
          FinitePhysicalGraph.encodedRow E (s+j+i.val) K := by
  have he : s+(n+4)+1=s+n+5 := by omega
  have hboundary :
      Fields.column E (s+(n+4)+1) (K+3)=
        StationaryTripleCycle.uniform (s+(n+4)+1) := by
    simpa only [he] using huN
  have walk := FinitePhysicalGraph.fields_finite_computed_walk E h s (n+4) K
    (by omega) hK (fun j hj => ho j (by omega)) hu hboundary
  have base : ∀ j, j<n → DecodedEdge code (a (j+4)) (a (j+5)) := by
    intro j hj
    obtain ⟨out,hrow,hmem⟩ := walk.2 (j+4) (by omega)
    refine ⟨out,?_,?_⟩
    · rw [core (j+4) (by omega)]
      exact hrow
    · rw [core (j+5) (by omega)]
      have hi : j+4+1=j+5 := by omega
      simpa only [hi] using hmem
  obtain ⟨f,hf⟩ := finite_history_fold D (DecodedEdge code)
    windowOK monitorOK delta allowedReset seed a n complete entry base windows monitors
  refine ⟨f,hf,?_⟩
  intro j hj i
  rw [lifted_history_value D delta seed a n f hf j hj i]
  have hi : i.val<5 := i.isLt
  have hc := core (j+i.val) (by omega)
  simpa only [Nat.add_assoc] using hc

/-- Original First228 supplies only the original finite Fields laws.
All entry, core-ID, history, monitor, geometry and boundary inputs above
remain explicit. No original196 instance or physical periodicity follows. -/
theorem first228_finite_history_fold {bCount qCount : Nat}
    (D : Table bCount qCount) (code : Fin bCount → Nat)
    (windowOK : Word bCount → Fin bCount → Prop)
    (monitorOK : Fin qCount → Fin bCount → Prop)
    (delta : Fin qCount → Fin bCount → Fin qCount)
    (allowedReset : Fin qCount → Prop)
    (seed : Fin qCount) (a : Nat → Fin bCount) (n : Nat)
    (complete : SuccessorComplete D (DecodedEdge code) windowOK monitorOK delta)
    (entry : Entry D delta allowedReset seed a)
    (windows : ∀ j, j<n → windowOK (window a j) (a (j+5)))
    (monitors : ∀ j, j<n →
      monitorOK (scan delta seed a (j+5)) (a (j+5)))
    (Q : Nat → List Nat) (h : First228 Q) (s K : Nat)
    (hK : K+5<(Q 0).length)
    (ho : ∀ j, j≤n+5 → origin (s+j)+1≤K)
    (hu : ∀ j, j≤n+4 →
      Fields.column (edge228 Q) (s+j) (K+3)=StationaryTripleCycle.uniform (s+j) ∧
      Fields.column (edge228 Q) (s+j) (K+4)=StationaryTripleCycle.uniform (s+j))
    (huN : Fields.column (edge228 Q) (s+n+5) (K+3)=
      StationaryTripleCycle.uniform (s+n+5))
    (core : ∀ j, j≤n+4 →
      code (a j)=FinitePhysicalGraph.encodedRow (edge228 Q) (s+j) K) :
    ∃ f : Nat → Fin D.count,
      Lifted D delta seed a n f ∧
      ∀ j, j≤n → ∀ i : Fin 5,
        code (D.history (f j) i)=
          FinitePhysicalGraph.encodedRow (edge228 Q) (s+j+i.val) K := by
  exact fields_finite_history_fold D code windowOK monitorOK delta allowedReset
    seed a n complete entry windows monitors (edge228 Q)
    (First228Fields.first228_column_laws Q h (s+n+5)) s K
    (Nat.le_refl _) hK ho hu huN core

#print axioms finite_history_fold
#print axioms lifted_history_value
#print axioms fields_finite_history_fold
#print axioms first228_finite_history_fold

end UniformSixRelaxationProbe.FiniteRetainedHistoryFold
