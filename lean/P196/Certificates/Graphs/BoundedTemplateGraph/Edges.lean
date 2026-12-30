import P196.Certificates.Graphs.BoundedTemplateGraph.Links

/-! Executable enumeration of every literal trim edge exactly once.
Deletion computes the unique possible target; the original equations and
safety test then accept or reject that candidate without approximation. -/

namespace PaperBoundedTemplateGraph

open Agent109 Agent109.Cert

def strip (left right : Nat) (W : Word) : Word :=
  (W.drop left).take (W.length-left-right)

theorem strip_exact (a b c d : Nat) (W : Word) :
    strip a b (List.replicate a c ++ W ++ List.replicate b d) = W := by
  have hl : (List.replicate a c ++ W ++ List.replicate b d).length-a-b = W.length := by
    simp only [List.length_append, List.length_replicate]
    omega
  unfold strip
  rw [hl, List.append_assoc, List.drop_left' (by simp : (List.replicate a c).length = a)]
  exact List.take_left

def target (s : State) (z : Trims) : State :=
  ⟨tOf s.c+tOf s.c, strip 0 z.j (Br s.c s.B s.A s.C),
    strip z.j1 z.j2 (Ar s.c s.B s.A s.C), strip z.k z.k (Cr s.c s.B s.A s.C)⟩

theorem target_of_raw (s t : State) (z : Trims) (he : RawLink s t z) : target s z = t := by
  have hb : strip 0 z.j (Br s.c s.B s.A s.C) = t.B := by
    rw [he.2.1]
    simpa only [List.replicate_zero, List.nil_append] using strip_exact 0 z.j t.c t.c t.B
  have ha : strip z.j1 z.j2 (Ar s.c s.B s.A s.C) = t.A := by
    rw [he.2.2.1]
    exact strip_exact z.j1 z.j2 t.c (18-t.c) t.A
  have hc : strip z.k z.k (Cr s.c s.B s.A s.C) = t.C := by
    rw [he.2.2.2]
    exact strip_exact z.k z.k (18-t.c) (18-t.c) t.C
  simp only [target, he.1, hb, ha, hc]

abbrev TrimCode := Nat × Nat × Nat × Nat
def encodeTrim (z : Trims) : TrimCode := (z.j,z.j1,z.j2,z.k)
def decodeTrim (x : TrimCode) : Trims := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩

theorem trim_decode_encode (z : Trims) : decodeTrim (encodeTrim z) = z := rfl
theorem trim_encode_decode (x : TrimCode) : encodeTrim (decodeTrim x) = x := rfl

theorem trim_decode_injective (x y : TrimCode) (he : decodeTrim x = decodeTrim y) : x = y :=
  (trim_encode_decode x).symm.trans ((congrArg encodeTrim he).trans (trim_encode_decode y))

def trimCodes (b : Nat) : List TrimCode :=
  cart (List.range (b+3)) (cart (List.range (b+3))
    (cart (List.range (b+3)) (List.range (b+3))))

def trimChoices (b : Nat) : List Trims := (trimCodes b).map decodeTrim

theorem mem_trimCodes (b : Nat) (z : Trims) : encodeTrim z ∈ trimCodes b ↔
    z.j ≤ b+2 ∧ z.j1 ≤ b+2 ∧ z.j2 ≤ b+2 ∧ z.k ≤ b+2 := by
  simp only [encodeTrim, trimCodes, mem_cart, List.mem_range]
  omega

theorem mem_trimChoices (b : Nat) (z : Trims) : z ∈ trimChoices b ↔
    z.j ≤ b+2 ∧ z.j1 ≤ b+2 ∧ z.j2 ≤ b+2 ∧ z.k ≤ b+2 := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    apply (mem_trimCodes b _).mp
    simpa only [trim_encode_decode] using hx
  · intro h
    exact List.mem_map.mpr ⟨encodeTrim z,(mem_trimCodes b z).mpr h,trim_decode_encode z⟩

theorem trimChoices_length (b : Nat) : (trimChoices b).length = (b+3)^4 := by
  simp only [trimChoices, List.length_map, trimCodes, cart_length, List.length_range]
  simp [Nat.pow_succ, Nat.mul_assoc]

theorem trimChoices_nodup (b : Nat) : (trimChoices b).Nodup := by
  have hn : (trimCodes b).Nodup :=
    cart_nodup _ _ List.nodup_range (cart_nodup _ _ List.nodup_range
      (cart_nodup _ _ List.nodup_range List.nodup_range))
  exact List.Pairwise.map decodeTrim (fun x y hne he => hne (trim_decode_injective x y he)) hn

structure Arc where
  source : State
  dest : State
  trims : Trims
  deriving DecidableEq, Repr

def candidateArc (x : State × Trims) : Arc := ⟨x.1,target x.1 x.2,x.2⟩

theorem candidateArc_injective (x y : State × Trims) (he : candidateArc x = candidateArc y) : x = y := by
  have hh := congrArg (fun e => (e.source,e.trims)) he
  exact hh

def candidates (b : Nat) : List (State × Trims) := cart (states b) (trimChoices b)

def edgeTest (b : Nat) (x : State × Trims) : Bool := decide (Edge b x.1 (target x.1 x.2) x.2)

def edges (b : Nat) : List Arc := ((candidates b).filter (edgeTest b)).map candidateArc

def edgeBound (b : Nat) : Nat := vertexCount b * (b+3)^4

theorem candidates_length (b : Nat) : (candidates b).length = edgeBound b := by
  rw [candidates, cart_length, states_length, trimChoices_length]
  rfl

theorem candidates_nodup (b : Nat) : (candidates b).Nodup :=
  cart_nodup _ _ (states_nodup b) (trimChoices_nodup b)

theorem mem_edges (b : Nat) (e : Arc) :
    e ∈ edges b ↔ Edge b e.source e.dest e.trims := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    have hh := (List.mem_filter.mp hx).2
    exact of_decide_eq_true hh
  · intro he
    have hc : (e.source,e.trims) ∈ candidates b :=
      (mem_cart _ _ _ _).mpr ⟨(mem_states b _).mpr he.1,
        (mem_trimChoices b _).mpr (each_trim_bounded b _ _ _ he.1 he.2.2.1)⟩
    have ht : target e.source e.trims = e.dest := target_of_raw _ _ _ he.2.2.1
    apply List.mem_map.mpr
    refine ⟨(e.source,e.trims),List.mem_filter.mpr ⟨hc,?_⟩,?_⟩
    · apply decide_eq_true
      simpa only [ht] using he
    · simp only [candidateArc, ht]

theorem edges_nodup (b : Nat) : (edges b).Nodup :=
  List.Pairwise.map candidateArc (fun x y hne he => hne (candidateArc_injective x y he))
    ((candidates_nodup b).filter (edgeTest b))

theorem edges_length_bound (b : Nat) : (edges b).length ≤ edgeBound b := by
  rw [edges, List.length_map, ←candidates_length b]
  exact List.length_filter_le _ _

theorem edge_vertices (b : Nat) (e : Arc) (he : e ∈ edges b) :
    e.source ∈ states b ∧ e.dest ∈ states b := by
  have hh := (mem_edges b e).mp he
  exact ⟨(mem_states b _).mpr hh.1,(mem_states b _).mpr hh.2.1⟩

theorem finite_graph (b : Nat) :
    (states b).Nodup ∧ (states b).length = vertexCount b ∧
    (edges b).Nodup ∧ (edges b).length ≤ vertexCount b*(b+3)^4 ∧
    (∀ s, s ∈ states b ↔ Vertex b s) ∧
    (∀ e, e ∈ edges b ↔ Edge b e.source e.dest e.trims) ∧
    (∀ e, e ∈ edges b → e.source ∈ states b ∧ e.dest ∈ states b) :=
  ⟨states_nodup b,states_length b,edges_nodup b,edges_length_bound b,
    mem_states b,mem_edges b,edge_vertices b⟩

end PaperBoundedTemplateGraph
