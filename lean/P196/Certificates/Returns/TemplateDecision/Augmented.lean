import P196.Certificates.Returns.TemplateDecision.Thresholds
import P196.Certificates.Returns.TemplateDecision.CycleSearch

/-! The source's literal finite accumulated-drift graph, including the
reset edges and the exact N_b^2*(L_b+1)*(2D_bL_b+1)^2 vertex count. -/

namespace PaperTemplateDecision

open Agent109 Agent109.Cert PaperBoundedTemplateGraph PaperFiniteArithmetic
open P196.PaperAdjacentTransferCounts

structure AugState where
  origin : State
  current : State
  clock : Nat
  driftG : Int
  driftH : Int
  deriving DecidableEq, Repr

abbrev AugCode := State × State × Nat × Int × Int

def encodeAug (a : AugState) : AugCode := (a.origin,a.current,a.clock,a.driftG,a.driftH)
def decodeAug (x : AugCode) : AugState := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩

theorem decode_encode_aug (a : AugState) : decodeAug (encodeAug a)=a := rfl
theorem encode_decode_aug (x : AugCode) : encodeAug (decodeAug x)=x := rfl

theorem decodeAug_injective (x y : AugCode) (he : decodeAug x=decodeAug y) : x=y :=
  (encode_decode_aug x).symm.trans ((congrArg encodeAug he).trans (encode_decode_aug y))

def augCodes (b : Nat) : List AugCode :=
  cart (states b) (cart (states b) (cart (List.range (lengthBound b+1))
    (cart (intRange (budget b)) (intRange (budget b)))))

def augStates (b : Nat) : List AugState := (augCodes b).map decodeAug

def AugValid (b : Nat) (a : AugState) : Prop :=
  a.origin∈states b ∧ a.current∈states b ∧ a.clock≤lengthBound b ∧
    -(budget b:Int)≤a.driftG ∧ a.driftG≤(budget b:Int) ∧
    -(budget b:Int)≤a.driftH ∧ a.driftH≤(budget b:Int)

instance (b : Nat) (a : AugState) : Decidable (AugValid b a) := by
  unfold AugValid
  infer_instance

theorem mem_augCodes (b : Nat) (a : AugState) : encodeAug a∈augCodes b ↔ AugValid b a := by
  simp only [encodeAug,augCodes,mem_cart,List.mem_range,mem_intRange,AugValid]
  constructor
  · rintro ⟨ho,hc,hk,hg,hh⟩
    exact ⟨ho,hc,by omega,hg.1,hg.2,hh.1,hh.2⟩
  · rintro ⟨ho,hc,hk,hg0,hg1,hh0,hh1⟩
    exact ⟨ho,hc,by omega,⟨hg0,hg1⟩,hh0,hh1⟩

theorem mem_augStates (b : Nat) (a : AugState) : a∈augStates b ↔ AugValid b a := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    apply (mem_augCodes b _).mp
    simpa only [encode_decode_aug] using hx
  · intro h
    exact List.mem_map.mpr ⟨encodeAug a,(mem_augCodes b a).mpr h,decode_encode_aug a⟩

def augmentedCount (b : Nat) : Nat :=
  vertexCount b^2*(lengthBound b+1)*(2*budget b+1)^2

theorem augStates_length (b : Nat) : (augStates b).length=augmentedCount b := by
  simp only [augStates,List.length_map,augCodes,cart_length,states_length,
    List.length_range,intRange_length,augmentedCount]
  simp [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem augStates_nodup (b : Nat) : (augStates b).Nodup := by
  have hh : (augCodes b).Nodup := cart_nodup _ _ (states_nodup b)
    (cart_nodup _ _ (states_nodup b) (cart_nodup _ _ List.nodup_range
      (cart_nodup _ _ (intRange_nodup _) (intRange_nodup _))))
  exact List.Pairwise.map decodeAug (fun x y hne he => hne (decodeAug_injective x y he)) hh

def start (s : State) : AugState := ⟨s,s,0,0,0⟩

def advance (a : AugState) (e : Arc) : AugState :=
  ⟨a.origin,e.dest,a.clock+1,a.driftG+gainG e.source e.trims,a.driftH+gainH e.source e.trims⟩

def Accept (a : AugState) : Prop :=
  a.current=a.origin ∧ 1≤a.clock ∧ 0≤a.driftG ∧ 0≤a.driftH

instance (a : AugState) : Decidable (Accept a) := by unfold Accept; infer_instance

abbrev AugArc := AugState × Option Arc

def augTarget (e : AugArc) : AugState :=
  match e.2 with
  | none => start e.1.origin
  | some a => advance e.1 a

def labels (b : Nat) : List (Option Arc) := none::(edges b).map some

def AugEdgeOK (b : Nat) (e : AugArc) : Prop :=
  match e.2 with
  | none => Accept e.1
  | some a => a∈edges b ∧ a.source=e.1.current ∧ e.1.clock<lengthBound b ∧ AugValid b (advance e.1 a)

instance (b : Nat) (e : AugArc) : Decidable (AugEdgeOK b e) := by
  unfold AugEdgeOK
  split <;> infer_instance

def augEdges (b : Nat) : List AugArc :=
  (cart (augStates b) (labels b)).filter (fun e => decide (AugEdgeOK b e))

theorem labels_nodup (b : Nat) : (labels b).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨by simp,?_⟩
  exact List.Pairwise.map some (fun x y hne he => hne (Option.some.inj he)) (edges_nodup b)

theorem mem_augEdges (b : Nat) (e : AugArc) :
    e∈augEdges b ↔ AugValid b e.1 ∧ AugEdgeOK b e := by
  rw [augEdges,List.mem_filter,mem_cart,mem_augStates,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hs,he⟩
    refine ⟨⟨hs,?_⟩,he⟩
    cases ht : e.2 with
    | none => simp only [ht,labels,List.mem_cons_self]
    | some a =>
      simp only [AugEdgeOK,ht] at he
      have hm : a∈edges b := he.1
      simp only [ht,labels,List.mem_cons,List.mem_map]
      exact Or.inr ⟨a,hm,rfl⟩

theorem augEdges_nodup (b : Nat) : (augEdges b).Nodup :=
  List.Pairwise.filter _ (cart_nodup _ _ (augStates_nodup b) (labels_nodup b))

theorem start_valid (b : Nat) (s : State) (hs : s∈states b) : AugValid b (start s) := by
  exact ⟨hs,hs,by simp [start],by simp [start],by simp [start],by simp [start],by simp [start]⟩

theorem aug_edge_vertices (b : Nat) (e : AugArc) (he : e∈augEdges b) :
    e.1∈augStates b ∧ augTarget e∈augStates b := by
  obtain ⟨hs,ht⟩ := (mem_augEdges b e).mp he
  refine ⟨(mem_augStates b e.1).mpr hs,(mem_augStates b _).mpr ?_⟩
  cases heq : e.2 with
  | none => simpa only [augTarget,heq] using start_valid b e.1.origin hs.1
  | some a =>
    have hh : AugValid b (advance e.1 a) := by
      have hfull : a∈edges b ∧ a.source=e.1.current ∧ e.1.clock<lengthBound b ∧ AugValid b (advance e.1 a) := by
        simpa only [AugEdgeOK,heq] using ht
      exact hfull.2.2.2
    simpa only [augTarget,heq] using hh

def augmentedGraph (b : Nat) : FiniteGraph AugState AugArc :=
  ⟨augStates b,augEdges b,Prod.fst,augTarget,augStates_nodup b,augEdges_nodup b,aug_edge_vertices b⟩

theorem augmented_graph_count (b : Nat) :
    (augmentedGraph b).vertices.length=
      vertexCount b^2*(lengthBound b+1)*(2*gainBound b*lengthBound b+1)^2 := by
  rw [show (augmentedGraph b).vertices=augStates b from rfl,augStates_length]
  simp only [augmentedCount,budget,Nat.mul_assoc]

theorem augmented_step_semantics (b : Nat) (a : AugState) (e : Arc) :
    (a,some e)∈(augmentedGraph b).edges ↔
      AugValid b a ∧ e∈edges b ∧ e.source=a.current ∧ a.clock<lengthBound b ∧ AugValid b (advance a e) :=
  mem_augEdges b (a,some e)

theorem augmented_reset_semantics (b : Nat) (a : AugState) :
    (a,none)∈(augmentedGraph b).edges ↔ AugValid b a ∧ Accept a :=
  mem_augEdges b (a,none)

end PaperTemplateDecision
