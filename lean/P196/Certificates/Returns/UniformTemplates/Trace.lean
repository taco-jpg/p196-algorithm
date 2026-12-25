import P196.Certificates.Returns.UniformTemplates.Search
import P196.Certificates.Returns.UniformTemplates.Realization
import P196.Certificates.Returns.UniformTemplates.Dickson
import P196.Certificates.Returns.TemplateDecision.Walks

/-! Infinite paths in the exact finite translation graph have genuine
ordinary realizations. Conversely strict growth and the proved increasing-
pair theorem extract a nonzero nonnegative closed walk from every such path. -/

namespace PaperUniformTemplates

open PaperClosedWalkBound P196.PaperAdjacentTransferCounts

def counterEdge {r : Nat} (v : Nat → Template r) (x : Nat → Fin r → Nat) (t : Nat) : Edge r :=
  (v t,v (t+1),fun i=>(x (t+1) i:Int)-(x t i:Int))

structure Trace (r B H D : Nat) where
  control : Nat → Template r
  counter : Nat → Fin r → Nat
  lower : ∀ t,Lower H (counter t)
  edge : ∀ t,counterEdge control counter t∈(graph r B H D).edges

namespace Trace

def atEdge {r B H D : Nat} (T : Trace r B H D) (t : Nat) : Edge r :=
  counterEdge T.control T.counter t

theorem vertex {r B H D : Nat} (T : Trace r B H D) (t : Nat) :
    T.control t∈vertices r B H := ((graph r B H D).edge_vertices _ (T.edge t)).1

theorem word_step {r B H D : Nat} (T : Trace r B H D) (hH : 0<H) (t : Nat) :
    Agent8.stepWord ((T.control t).word (T.counter t))=
      (T.control (t+1)).word (T.counter (t+1)) := by
  have he:=(mem_edges B H D hH _).mp (T.edge t)
  apply Template.uniform_actual H _ _ _ he.2.2.2.2.2 _ _ (T.lower t) (T.lower (t+1))
  intro i
  simp only [counterEdge]
  omega

def value {r B H D : Nat} (T : Trace r B H D) (t : Nat) : Nat :=
  Agent109.evalL ((T.control t).word (T.counter t))

theorem value_step {r B H D : Nat} (T : Trace r B H D) (hr : 0<r) (hH : 0<H) (t : Nat) :
    T.value t<T.value (t+1) := by
  have hv:=((mem_vertices B H hH _).mp (T.vertex t)).1
  have hp:=Template.word_value_positive hr B H hH _ hv _ (T.lower t)
  have hh:=P196.Certificates.Returns.CertificateToLychrel.Admissibility.stepWord_strict _ hp
  rw [←Agent109.Compat.stepWord_eq,T.word_step hH t] at hh
  exact hh

theorem value_strict {r B H D : Nat} (T : Trace r B H D) (hr : 0<r) (hH : 0<H)
    (i j : Nat) (hij : i<j) : T.value i<T.value j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · subst i
      exact T.value_step hr hH j
    · have hi : i<j := by omega
      exact Nat.lt_trans (ih hi) (T.value_step hr hH j)

theorem distinct_counters {r B H D : Nat} (T : Trace r B H D) (hr : 0<r) (hH : 0<H)
    (i j : Nat) (hij : i<j) (he : T.control i=T.control j) : T.counter i≠T.counter j := by
  intro hx
  have hh:=T.value_strict hr hH i j hij
  unfold value at hh
  rw [he,hx] at hh
  omega

def segment {r B H D : Nat} (T : Trace r B H D) (start length : Nat) : List (Edge r) :=
  (List.range length).map (fun t=>T.atEdge (start+t))

theorem segment_length {r B H D : Nat} (T : Trace r B H D) (start length : Nat) :
    (T.segment start length).length=length := by simp [segment]

theorem segment_chain {r B H D : Nat} (T : Trace r B H D) (start length : Nat) :
    (graph r B H D).Chain (T.control start) (T.control (start+length)) (T.segment start length) := by
  have hh:=PaperTemplateDecision.indexed_chain (graph r B H D)
    (fun t=>T.control (start+t)) (fun t=>T.atEdge (start+t)) length (by
      intro i _
      exact ⟨T.edge (start+i),rfl,by simp only [atEdge,counterEdge,graph,Nat.add_assoc]⟩)
  simpa only [Nat.add_zero] using hh

theorem segment_displacement {r B H D : Nat} (T : Trace r B H D)
    (start length : Nat) (i : Fin r) :
    displacement (T.segment start length) i=
      (T.counter (start+length) i:Int)-(T.counter start i:Int) := by
  induction length with
  | zero => simp [segment,displacement,sumOn]
  | succ n ih =>
    simp only [segment,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      displacement,sumOn_append,sumOn,Int.add_zero] at ih ⊢
    rw [ih]
    simp only [atEdge,counterEdge,Nat.add_assoc]
    omega

theorem growing_return {r B H D : Nat} (T : Trace r B H D) (hr : 0<r) (hH : 0<H) :
    ∃ (s : Template r) (es : List (Edge r)),GrowingWalk B H D false s es := by
  obtain ⟨i,j,hij,hctrl,hcoords,c,hstrict⟩:=finite_control_distinct_increasing_pair
    (vertices r B H) T.control T.vertex r T.counter (T.distinct_counters hr hH)
  have hlen : 0<j-i := by omega
  have he : i+(j-i)=j := by omega
  have hc:=T.segment_chain i (j-i)
  rw [he,←hctrl] at hc
  refine ⟨T.control i,T.segment i (j-i),hc,?_,?_,?_⟩
  · intro hn
    have hl:=T.segment_length i (j-i)
    rw [hn,List.length_nil] at hl
    omega
  · intro d
    rw [T.segment_displacement,he]
    have hh:=hcoords d
    omega
  · refine ⟨c,?_⟩
    rw [T.segment_displacement,he]
    omega

def Realizes {r B H D : Nat} (T : Trace r B H D) (n : Nat) : Prop :=
  ∀ t,Agent109.pairWord (Lychrel196.orbit n t)=(T.control t).word (T.counter t)

theorem realizes_of_initial {r B H D : Nat} (T : Trace r B H D) (hH : 0<H)
    (n : Nat) (h0 : Agent109.pairWord n=(T.control 0).word (T.counter 0)) : T.Realizes n := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    change Agent109.pairWord (Lychrel196.step (Lychrel196.orbit n t))=_
    rw [Agent109.Compat.pairWord_step,ih,T.word_step hH t]

theorem first_successor_safe {r B H D : Nat} (T : Trace r B H D) (hH : 0<H)
    (n : Nat) (hn : T.Realizes n) : Lychrel196.IsLychrel (Lychrel196.step n) := by
  intro k
  rw [Lychrel196.orbit_from_step]
  have hs:=((mem_vertices B H hH _).mp (T.vertex k)).2
  exact Template.safe_ordinary H _ hs _ (T.lower k) _ (hn k)

theorem ordinary_realization {r B H D : Nat} (T : Trace r B H D) (hr : 0<r) (hH : 0<H) :
    ∃ n,0<n ∧ T.Realizes n ∧ Lychrel196.IsLychrel (Lychrel196.step n) := by
  have hv:=((mem_vertices B H hH _).mp (T.vertex 0)).1
  obtain ⟨n,hn,h0⟩:=Template.ordinary_realization hr B H hH _ hv _ (T.lower 0)
  have he:=T.realizes_of_initial hH n h0
  exact ⟨n,hn,he,T.first_successor_safe hH n he⟩

end Trace

def OrdinaryWithin (r B H D : Nat) : Prop :=
  ∃ (n : Nat) (T : Trace r B H D),0<n ∧ T.Realizes n

theorem ordinary_within_growing_return {r : Nat} (B H D : Nat) (hr : 0<r) (hH : 0<H)
    (h : OrdinaryWithin r B H D) :
    ∃ (s : Template r) (es : List (Edge r)),GrowingWalk B H D false s es := by
  obtain ⟨_,T,_,_⟩:=h
  exact T.growing_return hr hH

end PaperUniformTemplates
