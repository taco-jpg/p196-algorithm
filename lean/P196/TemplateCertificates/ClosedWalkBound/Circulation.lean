import P196.TemplateCertificates.ClosedWalkBound.Counts

/-! From an actual closed walk to small positive edge multiplicities.
Incidence equations, weak weights, and all selected strict weights are
encoded in the proved normalized cone, and reconstructed as edge copies. -/

namespace PaperClosedWalkBound

open P196.PaperAdjacentTransferCounts

def graphMatrix {V E : Type} [DecidableEq V] (G : FiniteGraph V E)
    (v₀ : V) (edgeAt : Nat → E) (W : Nat → E → Int) (i : Nat) : Nat → Int :=
  if i<G.vertices.length then fun j => flow G (G.vertices.getD i v₀) (edgeAt j)
  else if i<2*G.vertices.length then
    fun j => -flow G (G.vertices.getD (i-G.vertices.length) v₀) (edgeAt j)
  else fun j => W (i-2*G.vertices.length) (edgeAt j)

def graphStrict (n : Nat) (strict : Nat → Bool) (i : Nat) : Bool :=
  if i<2*n then false else strict (i-2*n)

theorem graphMatrix_pos {V E : Type} [DecidableEq V] (G : FiniteGraph V E)
    (v₀ : V) (edgeAt : Nat → E) (W : Nat → E → Int) (i : Nat) (hi : i<G.vertices.length) :
    graphMatrix G v₀ edgeAt W i=fun j => flow G (G.vertices.getD i v₀) (edgeAt j) := by
  simp only [graphMatrix,if_pos hi]

theorem graphMatrix_neg {V E : Type} [DecidableEq V] (G : FiniteGraph V E)
    (v₀ : V) (edgeAt : Nat → E) (W : Nat → E → Int) (i : Nat) (hi : i<G.vertices.length) :
    graphMatrix G v₀ edgeAt W (G.vertices.length+i)=
      fun j => -flow G (G.vertices.getD i v₀) (edgeAt j) := by
  simp only [graphMatrix,if_neg (by omega : ¬G.vertices.length+i<G.vertices.length),
    if_pos (by omega : G.vertices.length+i<2*G.vertices.length),Nat.add_sub_cancel_left]

theorem graphMatrix_weight {V E : Type} [DecidableEq V] (G : FiniteGraph V E)
    (v₀ : V) (edgeAt : Nat → E) (W : Nat → E → Int) (i : Nat) :
    graphMatrix G v₀ edgeAt W (2*G.vertices.length+i)=fun j => W i (edgeAt j) := by
  simp only [graphMatrix,if_neg (by omega : ¬2*G.vertices.length+i<G.vertices.length),
    if_neg (by omega : ¬2*G.vertices.length+i<2*G.vertices.length),Nat.add_sub_cancel_left]

theorem graphStrict_weight (n i : Nat) (strict : Nat → Bool) :
    graphStrict n strict (2*n+i)=strict i := by
  simp only [graphStrict,if_neg (by omega : ¬2*n+i<2*n),Nat.add_sub_cancel_left]

theorem graphMatrix_bound {V E : Type} [DecidableEq V] (G : FiniteGraph V E)
    (v₀ : V) (edgeAt : Nat → E) (W : Nat → E → Int) (s r D : Nat)
    (he : ∀ j, j<s → edgeAt j∈G.edges)
    (hw : ∀ i, i<r → ∀ e, e∈G.edges → (W i e).natAbs≤D)
    (i j : Nat) (hi : i<2*G.vertices.length+r) (hj : j<s) :
    (graphMatrix G v₀ edgeAt W i j).natAbs≤max 1 D := by
  unfold graphMatrix
  split
  · exact Nat.le_trans (flow_bound G _ _) (Nat.le_max_left _ _)
  · split
    · rw [Int.natAbs_neg]
      exact Nat.le_trans (flow_bound G _ _) (Nat.le_max_left _ _)
    · exact Nat.le_trans (hw (i-2*G.vertices.length) (by omega) _ (he j hj)) (Nat.le_max_right _ _)

theorem graph_cone_iff {V E : Type} [DecidableEq V] (G : FiniteGraph V E)
    (v₀ : V) (edgeAt : Nat → E) (W : Nat → E → Int) (s r : Nat)
    (strict : Nat → Bool) (x : Nat → Int) :
    ConeValid s (2*G.vertices.length+r) (graphMatrix G v₀ edgeAt W)
      (graphStrict G.vertices.length strict) x ↔
    (∀ v, v∈G.vertices → dotOn (List.range s) (fun j => flow G v (edgeAt j)) x=0) ∧
    ∀ i, i<r → 0≤dotOn (List.range s) (fun j => W i (edgeAt j)) x ∧
      (strict i=true → 0<dotOn (List.range s) (fun j => W i (edgeAt j)) x) := by
  constructor
  · intro h
    constructor
    · intro v hv
      obtain ⟨i,hi,he⟩ := List.getElem_of_mem hv
      have hv' : G.vertices.getD i v₀=v := by
        simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] using he
      have hp := (h i (by omega)).1
      have hn := (h (G.vertices.length+i) (by omega)).1
      rw [graphMatrix_pos G v₀ edgeAt W i hi,hv'] at hp
      rw [graphMatrix_neg G v₀ edgeAt W i hi,hv',dotOn_neg_left] at hn
      omega
    · intro i hi
      have hh := h (2*G.vertices.length+i) (by omega)
      rwa [graphMatrix_weight,graphStrict_weight] at hh
  · rintro ⟨hflow,hw⟩ i hi
    by_cases hi1 : i<G.vertices.length
    · have hv : G.vertices.getD i v₀∈G.vertices := by
        simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi1,Option.getD_some]
          using List.getElem_mem (l:=G.vertices) hi1
      rw [graphMatrix_pos G v₀ edgeAt W i hi1,hflow _ hv]
      simp only [graphStrict,if_pos (by omega : i<2*G.vertices.length),Bool.false_eq_true,
        false_implies,Int.le_refl,and_self]
    · by_cases hi2 : i<2*G.vertices.length
      · have hj : i-G.vertices.length<G.vertices.length := by omega
        have he : i=G.vertices.length+(i-G.vertices.length) := by omega
        have hv : G.vertices.getD (i-G.vertices.length) v₀∈G.vertices := by
          simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
            using List.getElem_mem (l:=G.vertices) hj
        have hm : graphMatrix G v₀ edgeAt W i=
            fun j => -flow G (G.vertices.getD (i-G.vertices.length) v₀) (edgeAt j) := by
          simp only [graphMatrix,if_neg hi1,if_pos hi2]
        rw [hm,dotOn_neg_left,hflow _ hv,Int.neg_zero]
        simp only [graphStrict,if_pos hi2,Bool.false_eq_true,false_implies,Int.le_refl,and_self]
      · have hj : i-2*G.vertices.length<r := by omega
        have he : i=2*G.vertices.length+(i-2*G.vertices.length) := by omega
        have hh := hw (i-2*G.vertices.length) hj
        have hm : graphMatrix G v₀ edgeAt W i=fun j => W (i-2*G.vertices.length) (edgeAt j) := by
          simp only [graphMatrix,if_neg hi1,if_neg hi2]
        simpa only [hm,graphStrict,if_neg hi2] using hh

theorem indexed_counts {E : Type} [DecidableEq E] (support w : List E) (d : E)
    (hn : support.Nodup) (hs : w⊆support) (f : E → Int) :
    dotOn (List.range support.length) (fun j => f (support.getD j d))
      (fun j => (w.count (support.getD j d):Int))=sumOn w f := by
  unfold dotOn
  rw [sumOn_congr _ _ (fun j => (w.count (support.getD j d):Int)*f (support.getD j d))
    (by intro j _; exact Int.mul_comm _ _)]
  rw [sumOn_index support d (fun e => (w.count e:Int)*f e)]
  exact sumOn_counts support w hn hs f

/-- A small balanced list of actual edge copies, with exactly the original
closed walk's support and all requested strict weight coordinates retained. -/
theorem small_circulation_copies {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : FiniteGraph V E) (W : Nat → E → Int) (r edgeBound D : Nat)
    (strict : Nat → Bool) (hE : G.edges.length≤edgeBound)
    (hW : ∀ i, i<r → ∀ e, e∈G.edges → (W i e).natAbs≤D)
    (s : V) (w : List E) (hwalk : G.Chain s s w) (hne : w≠[])
    (hw : ∀ i, i<r → 0≤sumOn w (W i) ∧ (strict i=true → 0<sumOn w (W i))) :
    ∃ copies : List E, copies⊆G.edges ∧ 0<copies.length ∧ copies.length≤walkBound edgeBound D ∧
      (∀ e, e∈copies ↔ e∈w) ∧
      (∀ v, (copies.filter (fun e => decide (G.source e=v))).length=
        (copies.filter (fun e => decide (G.target e=v))).length) ∧
      ∀ i, i<r → 0≤sumOn copies (W i) ∧ (strict i=true → 0<sumOn copies (W i)) := by
  let support := edgeSupport w
  let d := w.head hne
  let edgeAt := fun j => support.getD j d
  let m := fun j => (w.count (edgeAt j):Int)
  have hn : support.Nodup := edgeSupport_nodup w
  have hsw : ∀ e, e∈support ↔ e∈w := mem_edgeSupport w
  have hws : w⊆support := fun e he => (hsw e).mpr he
  have hsg : support⊆G.edges := fun e he => chain_edges G s s w hwalk ((hsw e).mp he)
  have hs : 0<support.length := List.length_pos_of_mem ((hsw d).mpr (List.head_mem hne))
  have hsE : support.length≤edgeBound := Nat.le_trans
    (PaperFiniteArithmetic.nodup_subset_length support G.edges hn hsg) hE
  have heS (j : Nat) (hj : j<support.length) : edgeAt j∈support := by
    simpa only [edgeAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
      using List.getElem_mem (l:=support) hj
  have hm (j : Nat) (hj : j<support.length) : 0<m j := by
    have hh := List.count_pos_iff.mpr ((hsw _).mp (heS j hj))
    dsimp only [m]
    omega
  have hinit : ConeValid support.length (2*G.vertices.length+r)
      (graphMatrix G s edgeAt W) (graphStrict G.vertices.length strict) m := by
    apply (graph_cone_iff G s edgeAt W support.length r strict m).mpr
    constructor
    · intro v _
      rw [indexed_counts support w d hn hws]
      have hh := chain_flow G s s v w hwalk
      simpa only [Int.sub_self] using hh
    · intro i hi
      rw [indexed_counts support w d hn hws]
      exact hw i hi
  obtain ⟨K,z,hK,hKb,hsum,hz,hcz⟩ := small_cone_vector_source support.length
    (2*G.vertices.length+r) edgeBound D (graphMatrix G s edgeAt W)
    (graphStrict G.vertices.length strict) hs hsE
    (by
      intro i hi j hj
      exact graphMatrix_bound G s edgeAt W support.length r D
        (fun j hj => hsg (heS j hj)) hW i j hi hj)
    ⟨m,hm,hinit⟩
  have hcone := (graph_cone_iff G s edgeAt W support.length r strict z).mp hcz
  let copies := edgeCopies support d (fun j => (z j).toNat)
  have hk (j : Nat) (hj : j<support.length) : 0<(z j).toNat := by have hh:=hz j hj; omega
  have hcopySupport (e : E) : e∈copies ↔ e∈w :=
    (edgeCopies_support support d _ hk e).trans (hsw e)
  have hcopies : copies⊆G.edges := fun e he => chain_edges G s s w hwalk ((hcopySupport e).mp he)
  have hweight (f : E → Int) : sumOn copies f=
      dotOn (List.range support.length) (fun j => f (edgeAt j)) z := by
    rw [sumOn_edgeCopies]
    apply sumOn_congr
    intro j hj
    have hp:=hz j (List.mem_range.mp hj)
    have hcast : ((z j).toNat:Int)=z j := by omega
    rw [hcast]
    exact Int.mul_comm _ _
  have hlen : copies.length=K := by
    have hh := hweight (fun _ => 1)
    rw [sumOn_one] at hh
    simp only [dotOn,Int.one_mul] at hh
    rw [hsum] at hh
    omega
  refine ⟨copies,hcopies,(by omega),(by omega),hcopySupport,?_,?_⟩
  · intro v
    have hf : sumOn copies (flow G v)=0 := by
      by_cases hv : v∈G.vertices
      · rw [hweight]
        exact hcone.1 v hv
      · rw [sumOn_congr _ _ (fun _ => 0),sumOn_zero]
        intro e he
        have hev:=G.edge_vertices e (hcopies he)
        have hsne : G.source e≠v := by intro heq; exact hv (heq ▸ hev.1)
        have htne : G.target e≠v := by intro heq; exact hv (heq ▸ hev.2)
        simp only [flow,if_neg hsne,if_neg htne,Int.sub_self]
    rw [flow_filter_balance] at hf
    omega
  · intro i hi
    rw [hweight]
    exact hcone.2 i hi

end PaperClosedWalkBound
