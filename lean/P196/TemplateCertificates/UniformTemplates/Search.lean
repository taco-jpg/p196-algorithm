import P196.TemplateCertificates.UniformTemplates.Enumeration
import P196.TemplateCertificates.ClosedWalkBound.Main

/-! The exact closed-walk bound gives complete finite searches for either
nonzero nonnegative displacement or strictly positive displacement in all
independent coordinates. Every edge remains the actual tested translation. -/

namespace PaperUniformTemplates

open PaperClosedWalkBound P196.PaperAdjacentTransferCounts

instance finExistsDecidable {r : Nat} (P : Fin r → Prop) [DecidablePred P] :
    Decidable (∃ i,P i) :=
  if h : ∀ i,¬P i then isFalse (fun ⟨i,hi⟩=>h i hi)
  else isTrue (by
    classical
    apply Classical.byContradiction
    intro hn
    exact h (fun i hi=>hn ⟨i,hi⟩))

def displacement {r : Nat} (es : List (Edge r)) (i : Fin r) : Int :=
  sumOn es (fun e=>e.2.2 i)

def Growing {r : Nat} (all : Bool) (z : Fin r → Int) : Prop :=
  (∀ i,0≤z i) ∧ (if all then ∀ i,0<z i else ∃ i,0<z i)

instance {r : Nat} (all : Bool) (z : Fin r → Int) : Decidable (Growing all z) := by
  unfold Growing
  cases all <;> simp only [Bool.false_eq_true,if_false,if_true] <;> infer_instance

def GrowingWalk {r : Nat} (B H D : Nat) (all : Bool) (s : Template r) (es : List (Edge r)) : Prop :=
  (graph r B H D).Chain s s es ∧ es≠[] ∧ Growing all (displacement es)

def lengthBound (r B D : Nat) : Nat := walkBound (edgeCount r B D) D

theorem lengthBound_source (r B D : Nat) :
    lengthBound r B D=((edgeCount r B D+1)*max 1 D)^(edgeCount r B D+1) := rfl

def weight {r : Nat} (j : Nat) (e : Edge r) : Int :=
  if h : j<r then e.2.2 ⟨j,h⟩ else 0

theorem weight_coordinate {r : Nat} (i : Fin r) (e : Edge r) : weight i.val e=e.2.2 i := by
  simp only [weight,dif_pos i.isLt]

theorem weight_bound {r : Nat} (B H D : Nat) (hH : 0<H)
    (j : Nat) (e : Edge r) (he : e∈(graph r B H D).edges) : (weight j e).natAbs≤D := by
  unfold weight
  split
  · rename_i hj
    have hb:=((mem_edges B H D hH e).mp he).2.2.2.2.1 ⟨j,hj⟩
    have ha:=Int.natAbs_eq (e.2.2 ⟨j,hj⟩)
    omega
  · simp

theorem sum_weight_coordinate {r : Nat} (es : List (Edge r)) (i : Fin r) :
    sumOn es (weight i.val)=displacement es i := by
  apply sumOn_congr
  intro e _
  exact weight_coordinate i e

theorem shorten_growing_walk {r : Nat} (B H D : Nat) (hH : 0<H)
    (all : Bool) (s : Template r) (es : List (Edge r)) (h : GrowingWalk B H D all s es) :
    ∃ out,GrowingWalk B H D all s out ∧ out.length≤lengthBound r B D := by
  obtain ⟨hc,hne,hg⟩:=h
  have hweights : ∀ j,j<r → ∀ e,e∈(graph r B H D).edges → (weight j e).natAbs≤D :=
    fun j _ e he=>weight_bound B H D hH j e he
  cases all with
  | false =>
    have hp : ∃ i,0<displacement es i := hg.2
    obtain ⟨i,hi⟩:=hp
    have hnon : ∀ j,j<r → 0≤sumOn es (weight j) := by
      intro j hj
      rw [sum_weight_coordinate es ⟨j,hj⟩]
      exact hg.1 _
    obtain ⟨out,hout,hpos,hlen,houtn,j,hj,houtp⟩:=closed_walk_some_positive_bound
      (graph r B H D) weight r (edgeCount r B D) D (edges_bound r B H D) hweights
      s es hc hne hnon ⟨i.val,i.isLt,by rwa [sum_weight_coordinate es i]⟩
    refine ⟨out,⟨hout,List.length_pos_iff.mp hpos,?_,?_⟩,hlen⟩
    · intro i
      simpa only [sum_weight_coordinate out i] using houtn i.val i.isLt
    · exact ⟨⟨j,hj⟩,by rwa [sum_weight_coordinate out ⟨j,hj⟩] at houtp⟩
  | true =>
    have hp : ∀ i,0<displacement es i := hg.2
    have hpos : ∀ j,j<r → 0<sumOn es (weight j) := by
      intro j hj
      rw [sum_weight_coordinate es ⟨j,hj⟩]
      exact hp _
    obtain ⟨out,hout,hne',hlen,houtp⟩:=closed_walk_all_positive_bound
      (graph r B H D) weight r (edgeCount r B D) D (edges_bound r B H D) hweights
      s es hc hne hpos
    have hh : ∀ i,0<displacement out i := by
      intro i
      simpa only [sum_weight_coordinate out i] using houtp i.val i.isLt
    exact ⟨out,⟨hout,List.length_pos_iff.mp hne',fun i=>Int.le_of_lt (hh i),hh⟩,hlen⟩

def candidates (r B H D : Nat) : List (Template r × List (Edge r)) :=
  (List.range (lengthBound r B D+1)).flatMap (fun k=>(graph r B H D).closedWalks k)

def decideGrowing (r B H D : Nat) (all : Bool) : Bool :=
  (candidates r B H D).any (fun p=>decide (p.2≠[] ∧ Growing all (displacement p.2)))

theorem mem_candidates {r : Nat} (B H D : Nat) (s : Template r) (es : List (Edge r)) :
    (s,es)∈candidates r B H D ↔
      s∈vertices r B H ∧ es.length≤lengthBound r B D ∧ (graph r B H D).Chain s s es := by
  simp only [candidates,List.mem_flatMap,List.mem_range,FiniteGraph.mem_closedWalks]
  constructor
  · rintro ⟨k,hk,hs,hlen,hc⟩
    exact ⟨hs,by omega,hc⟩
  · rintro ⟨hs,hlen,hc⟩
    exact ⟨es.length,by omega,hs,rfl,hc⟩

theorem growing_walk_source {r : Nat} (B H D : Nat) (all : Bool)
    (s : Template r) (es : List (Edge r)) (h : GrowingWalk B H D all s es) :
    s∈vertices r B H := by
  cases es with
  | nil => exact False.elim (h.2.1 rfl)
  | cons e es =>
    have he:=(graph r B H D).edge_vertices e h.1.1
    rw [h.1.2.1] at he
    exact he.1

theorem decideGrowing_short_iff {r : Nat} (B H D : Nat) (all : Bool) :
    decideGrowing r B H D all=true ↔
      ∃ (s : Template r) (es : List (Edge r)),GrowingWalk B H D all s es ∧ es.length≤lengthBound r B D := by
  rw [decideGrowing,List.any_eq_true]
  constructor
  · rintro ⟨⟨s,es⟩,hm,hg⟩
    obtain ⟨_,hlen,hc⟩:=(mem_candidates B H D s es).mp hm
    obtain ⟨hne,hg⟩:=of_decide_eq_true hg
    exact ⟨s,es,⟨hc,hne,hg⟩,hlen⟩
  · rintro ⟨s,es,hg,hlen⟩
    exact ⟨(s,es),(mem_candidates B H D s es).mpr
      ⟨growing_walk_source B H D all s es hg,hlen,hg.1⟩,
      by simpa only [decide_eq_true_eq] using hg.2⟩

theorem decideGrowing_iff {r : Nat} (B H D : Nat) (hH : 0<H) (all : Bool) :
    decideGrowing r B H D all=true ↔ ∃ (s : Template r) (es : List (Edge r)),GrowingWalk B H D all s es := by
  rw [decideGrowing_short_iff]
  constructor
  · rintro ⟨s,es,hg,_⟩
    exact ⟨s,es,hg⟩
  · rintro ⟨s,es,hg⟩
    obtain ⟨out,hout,hlen⟩:=shorten_growing_walk B H D hH all s es hg
    exact ⟨s,out,hout,hlen⟩

theorem decideGrowing_false_iff {r : Nat} (B H D : Nat) (hH : 0<H) (all : Bool) :
    decideGrowing r B H D all=false ↔ ¬∃ (s : Template r) (es : List (Edge r)),GrowingWalk B H D all s es := by
  constructor
  · intro hf he
    have ht:=(decideGrowing_iff B H D hH all).mpr he
    rw [hf] at ht
    cases ht
  · intro hn
    cases he : decideGrowing r B H D all with
    | false => rfl
    | true => exact False.elim (hn ((decideGrowing_iff B H D hH all).mp he))

end PaperUniformTemplates
