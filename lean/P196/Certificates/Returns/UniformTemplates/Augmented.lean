import P196.Certificates.Returns.UniformTemplates.Repeat
import P196.Certificates.Returns.TemplateDecision.CycleSearch

/-! The literal finite accumulated-drift graph of REPORT201.6. Its
vertices remember origin, current template, elapsed length and every
independent signed displacement. Reset edges test the chosen growth mode. -/

namespace PaperUniformTemplates

open PaperFiniteArithmetic PaperBoundedTemplateGraph P196.PaperAdjacentTransferCounts

structure AugState (r : Nat) where
  origin : Template r
  current : Template r
  clock : Nat
  drift : Fin r → Int
  deriving DecidableEq

abbrev AugCode (r : Nat) := Template r × Template r × Nat × (Fin r → Int)

def encodeAug {r : Nat} (a : AugState r) : AugCode r := (a.origin,a.current,a.clock,a.drift)
def decodeAug {r : Nat} (c : AugCode r) : AugState r := ⟨c.1,c.2.1,c.2.2.1,c.2.2.2⟩

theorem encode_decode_aug {r : Nat} (c : AugCode r) : encodeAug (decodeAug c)=c := rfl
theorem decode_encode_aug {r : Nat} (a : AugState r) : decodeAug (encodeAug a)=a := rfl

theorem decodeAug_injective {r : Nat} (a b : AugCode r) (h : decodeAug a=decodeAug b) : a=b :=
  (encode_decode_aug a).symm.trans ((congrArg encodeAug h).trans (encode_decode_aug b))

def budget (r B D : Nat) : Nat := D*lengthBound r B D

def augCodes (r B D : Nat) : List (AugCode r) :=
  cart (templates r B) (cart (templates r B) (cart (List.range (lengthBound r B D+1))
    (choices r (fun _=>intRange (budget r B D)))))

def augStates (r B D : Nat) : List (AugState r) := (augCodes r B D).map decodeAug

def AugValid {r : Nat} (B D : Nat) (a : AugState r) : Prop :=
  a.origin∈templates r B ∧ a.current∈templates r B ∧ a.clock≤lengthBound r B D ∧
    ∀ i,-(budget r B D:Int)≤a.drift i ∧ a.drift i≤(budget r B D:Int)

instance {r : Nat} (B D : Nat) (a : AugState r) : Decidable (AugValid B D a) := by
  unfold AugValid
  infer_instance

theorem mem_augCodes {r : Nat} (B D : Nat) (a : AugState r) :
    encodeAug a∈augCodes r B D ↔ AugValid B D a := by
  simp only [encodeAug,augCodes,mem_cart,List.mem_range,mem_choices,mem_intRange,AugValid]
  constructor
  · rintro ⟨ho,hc,hk,hd⟩
    exact ⟨ho,hc,by omega,hd⟩
  · rintro ⟨ho,hc,hk,hd⟩
    exact ⟨ho,hc,by omega,hd⟩

theorem mem_augStates {r : Nat} (B D : Nat) (a : AugState r) :
    a∈augStates r B D ↔ AugValid B D a := by
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp h
    apply (mem_augCodes B D _).mp
    simpa only [encode_decode_aug] using hc
  · intro h
    exact List.mem_map.mpr ⟨encodeAug a,(mem_augCodes B D a).mpr h,decode_encode_aug a⟩

def augmentedCount (r B D : Nat) : Nat :=
  (vertexCount r B)^2*(lengthBound r B D+1)*(2*budget r B D+1)^r

theorem augStates_length (r B D : Nat) : (augStates r B D).length=augmentedCount r B D := by
  simp only [augStates,List.length_map,augCodes,cart_length,templates_length,
    choices_const_length,List.length_range,intRange_length,augmentedCount,Nat.pow_succ]
  ac_rfl

theorem augStates_nodup (r B D : Nat) : (augStates r B D).Nodup := by
  have h : (augCodes r B D).Nodup := cart_nodup _ _ (templates_nodup r B)
    (cart_nodup _ _ (templates_nodup r B) (cart_nodup _ _ List.nodup_range
      (choices_nodup _ _ (fun _=>intRange_nodup (budget r B D)))))
  exact List.Pairwise.map decodeAug (fun a b hn he=>hn (decodeAug_injective a b he)) h

def start {r : Nat} (v : Template r) : AugState r := ⟨v,v,0,fun _=>0⟩
def advance {r : Nat} (a : AugState r) (e : Edge r) : AugState r :=
  ⟨a.origin,e.2.1,a.clock+1,fun i=>a.drift i+e.2.2 i⟩

def Accept {r : Nat} (all : Bool) (a : AugState r) : Prop :=
  a.current=a.origin ∧ 0<a.clock ∧ Growing all a.drift

instance {r : Nat} (all : Bool) (a : AugState r) : Decidable (Accept all a) := by
  unfold Accept
  infer_instance

abbrev AugArc (r : Nat) := AugState r × Option (Edge r)

def augTarget {r : Nat} (e : AugArc r) : AugState r :=
  match e.2 with
  | none => start e.1.origin
  | some a => advance e.1 a

def labels (r B H D : Nat) : List (Option (Edge r)) := none::(edges r B H D).map some

def AugEdgeOK {r : Nat} (B H D : Nat) (all : Bool) (e : AugArc r) : Prop :=
  match e.2 with
  | none => Accept all e.1
  | some a => a∈edges r B H D ∧ a.1=e.1.current ∧ e.1.clock<lengthBound r B D ∧
      AugValid B D (advance e.1 a)

instance {r : Nat} (B H D : Nat) (all : Bool) (e : AugArc r) : Decidable (AugEdgeOK B H D all e) := by
  unfold AugEdgeOK
  split <;> infer_instance

def augEdges (r B H D : Nat) (all : Bool) : List (AugArc r) :=
  (cart (augStates r B D) (labels r B H D)).filter (fun e=>decide (AugEdgeOK B H D all e))

theorem labels_nodup (r B H D : Nat) : (labels r B H D).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨by simp,?_⟩
  exact List.Pairwise.map some (fun a b hn he=>hn (Option.some.inj he)) (edges_nodup r B H D)

theorem mem_augEdges {r : Nat} (B H D : Nat) (all : Bool) (e : AugArc r) :
    e∈augEdges r B H D all ↔ AugValid B D e.1 ∧ AugEdgeOK B H D all e := by
  rw [augEdges,List.mem_filter,mem_cart,mem_augStates,decide_eq_true_eq]
  constructor
  · exact fun h=>⟨h.1.1,h.2⟩
  · rintro ⟨hs,he⟩
    refine ⟨⟨hs,?_⟩,he⟩
    cases ht : e.2 with
    | none => simp only [ht,labels,List.mem_cons_self]
    | some a =>
      simp only [AugEdgeOK,ht] at he
      simp only [ht,labels,List.mem_cons,List.mem_map]
      exact Or.inr ⟨a,he.1,rfl⟩

theorem augEdges_nodup (r B H D : Nat) (all : Bool) : (augEdges r B H D all).Nodup :=
  List.Pairwise.filter _ (cart_nodup _ _ (augStates_nodup r B D) (labels_nodup r B H D))

theorem start_valid {r : Nat} (B D : Nat) (s : Template r) (hs : s∈templates r B) :
    AugValid B D (start s) := by
  refine ⟨hs,hs,by simp [start],?_⟩
  intro i
  simp [start]

theorem aug_edge_vertices {r : Nat} (B H D : Nat) (all : Bool) (e : AugArc r)
    (he : e∈augEdges r B H D all) :
    e.1∈augStates r B D ∧ augTarget e∈augStates r B D := by
  obtain ⟨hs,ht⟩:=(mem_augEdges B H D all e).mp he
  refine ⟨(mem_augStates B D _).mpr hs,(mem_augStates B D _).mpr ?_⟩
  cases hlabel : e.2 with
  | none => simpa only [augTarget,hlabel] using start_valid B D e.1.origin hs.1
  | some a =>
    simp only [AugEdgeOK,hlabel] at ht
    simpa only [augTarget,hlabel] using ht.2.2.2

def augmentedGraph (r B H D : Nat) (all : Bool) : FiniteGraph (AugState r) (AugArc r) :=
  ⟨augStates r B D,augEdges r B H D all,Prod.fst,augTarget,
    augStates_nodup r B D,augEdges_nodup r B H D all,aug_edge_vertices B H D all⟩

theorem augmented_graph_count (r B H D : Nat) (all : Bool) :
    (augmentedGraph r B H D all).vertices.length=
      (vertexCount r B)^2*(lengthBound r B D+1)*(2*D*lengthBound r B D+1)^r := by
  rw [show (augmentedGraph r B H D all).vertices=augStates r B D from rfl,augStates_length]
  simp only [augmentedCount,budget,Nat.mul_assoc]

theorem augmented_step_semantics {r : Nat} (B H D : Nat) (all : Bool) (a : AugState r) (e : Edge r) :
    (a,some e)∈(augmentedGraph r B H D all).edges ↔
      AugValid B D a ∧ e∈edges r B H D ∧ e.1=a.current ∧ a.clock<lengthBound r B D ∧
        AugValid B D (advance a e) := mem_augEdges B H D all (a,some e)

theorem augmented_reset_semantics {r : Nat} (B H D : Nat) (all : Bool) (a : AugState r) :
    (a,none)∈(augmentedGraph r B H D all).edges ↔ AugValid B D a ∧ Accept all a :=
  mem_augEdges B H D all (a,none)

end PaperUniformTemplates
