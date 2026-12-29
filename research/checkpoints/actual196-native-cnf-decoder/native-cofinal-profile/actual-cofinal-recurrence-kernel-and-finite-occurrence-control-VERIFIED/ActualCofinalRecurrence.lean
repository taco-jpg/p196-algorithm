import HCWeightedModActual714
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J K : Nat} {A : Type}

/-- Finite compactness of monotone width-tail predicates. Past one
    uniform threshold, every realized list member is cofinally
    realized. The list is a finite observation index, not a sampled orbit. -/
theorem finite_monotone_tail (L : List A) (P : A → Nat → Prop)
    (hm : ∀ a l m, l≤m → P a m → P a l) :
    ∃ D : Nat, ∀ a∈L, P a D → ∀ B : Nat, P a B := by
  classical
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons a as ih =>
    obtain ⟨d,hd⟩ := ih
    by_cases ha : ∀ B, P a B
    · refine ⟨d,?_⟩
      intro b hb hp
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ha
      · exact hd b hb hp
    · have hn : ∃ n, ¬P a n :=
        Classical.byContradiction (fun hnone => ha (fun B => Classical.byContradiction (fun hB => hnone ⟨B,hB⟩)))
      obtain ⟨n,hn⟩ := hn
      refine ⟨max n d,?_⟩
      intro b hb hp
      rcases List.mem_cons.mp hb with rfl|hb
      · exact False.elim (hn (hm _ n _ (Nat.le_max_left _ _) hp))
      · exact hd b hb (hm b d _ (Nat.le_max_right _ _) hp)

/-- The actual original folded word has nondecreasing pair width;
    its unbounded width is the previously verified actual_long_pairs. -/
theorem actual_pairs_width_mono (t u : Nat) (h : t≤u) :
    (actualWord t).pairs.length≤(actualWord u).pairs.length := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (ih (by omega)) (link_pairs_mono (actual_link (t+k)))

/-- Exact actual observation at a real orbit time: complete HC state,
    actual literal center, pair parity, and arbitrary finite observer. -/
def actualObservation (G : DFA K) (t : Nat) : ActionTailVertex K :=
  (cellOf hcProfile (actualWord t) (fold_center_valid _ _ (actual_admissible t)),
    parityOf (actualWord t).pairs.length,G.run G.start (actualWord t).pairs)

theorem actualObservation_spec (G : DFA K) (t : Nat) :
    hcProfile.run hcProfile.start (actualWord t).pairs=(actualObservation G t).1.1 ∧
    (actualWord t).center=slotCenter (actualObservation G t).1.2.val ∧
    (actualWord t).pairs.length%2=(actualObservation G t).2.1.val ∧
    G.run G.start (actualWord t).pairs=(actualObservation G t).2.2 := by
  refine ⟨rfl,?_,rfl,rfl⟩
  exact (slot_code _ (fold_center_valid _ _ (actual_admissible t))).symm

def observationVertices (K : Nat) : List (ActionTailVertex K) :=
  (List.finRange HCStates).flatMap (fun i =>
    (List.finRange 11).flatMap (fun z =>
      (List.finRange 2).flatMap (fun r =>
        (List.finRange K).map (fun g => ((i,z),r,g)))))

theorem observationVertices_all (a : ActionTailVertex K) : a∈observationVertices K := by
  rcases a with ⟨⟨i,z⟩,r,g⟩
  exact List.mem_flatMap.mpr ⟨i,List.mem_ofFn.mpr ⟨_,rfl⟩,
    List.mem_flatMap.mpr ⟨z,List.mem_ofFn.mpr ⟨_,rfl⟩,
      List.mem_flatMap.mpr ⟨r,List.mem_ofFn.mpr ⟨_,rfl⟩,
        List.mem_map.mpr ⟨g,List.mem_ofFn.mpr ⟨_,rfl⟩,rfl⟩⟩⟩⟩

def ActualCofinalVertex (G : DFA K) (a : ActionTailVertex K) : Prop :=
  ∀ B, ∃ t : Nat, B≤(actualWord t).pairs.length ∧ actualObservation G t=a

/-- Edge cofinal along the ACTUAL original orbit, much stronger than
    occurrence once, and distinct from a merely physical cofinal Link. -/
def ActualCofinalEdge (G : DFA K) (a b : ActionTailVertex K) : Prop :=
  ∀ B, ∃ t : Nat, B≤(actualWord t).pairs.length ∧
    actualObservation G t=a ∧ actualObservation G (t+1)=b

theorem actual_cofinal_vertex_exists (G : DFA K) : ∃ a, ActualCofinalVertex G a := by
  let P (a : ActionTailVertex K) (B : Nat) :=
    ∃ t, B≤(actualWord t).pairs.length ∧ actualObservation G t=a
  have hm : ∀ a l m, l≤m → P a m → P a l := by
    intro a l m hle hp
    obtain ⟨t,ht,ha⟩ := hp
    exact ⟨t,Nat.le_trans hle ht,ha⟩
  have H : ∀ B, ∃ a∈observationVertices K, P a B := by
    intro B
    obtain ⟨t,ht⟩ := actual_long_pairs B
    exact ⟨actualObservation G t,observationVertices_all _,t,Nat.le_of_lt ht,rfl⟩
  obtain ⟨a,_,ha⟩ := finite_cofinal_fiber _ P hm H
  exact ⟨a,ha⟩

theorem actual_cofinal_edge_vertices (G : DFA K) {a b : ActionTailVertex K}
    (h : ActualCofinalEdge G a b) :
    ActualCofinalVertex G a ∧ ActualCofinalVertex G b := by
  constructor
  · intro B
    obtain ⟨t,ht,ha,_⟩ := h B
    exact ⟨t,ht,ha⟩
  · intro B
    obtain ⟨t,ht,_,hb⟩ := h B
    exact ⟨t+1,Nat.le_trans ht (link_pairs_mono (actual_link t)),hb⟩

/-- Uniform finite observation escape: past a single literal width
    threshold D, EVERY actual step gives an edge that occurs cofinally
    on the actual orbit. No finite observed sample can supply this
    property; it follows from finite monotone-tail compactness. -/
theorem actual_edge_tail_uniform (G : DFA K) :
    ∃ D : Nat, ∀ t, D≤(actualWord t).pairs.length →
      ActualCofinalEdge G (actualObservation G t) (actualObservation G (t+1)) := by
  let L := (observationVertices K).flatMap (fun a => (observationVertices K).map (fun b => (a,b)))
  let P (ab : ActionTailVertex K × ActionTailVertex K) (B : Nat) :=
    ∃ t, B≤(actualWord t).pairs.length ∧ actualObservation G t=ab.1 ∧
      actualObservation G (t+1)=ab.2
  have hm : ∀ a l m, l≤m → P a m → P a l := by
    intro a l m hle hp
    obtain ⟨t,ht,ha,hb⟩ := hp
    exact ⟨t,Nat.le_trans hle ht,ha,hb⟩
  obtain ⟨D,hD⟩ := finite_monotone_tail L P hm
  refine ⟨D,?_⟩
  intro t ht
  have hmem : (actualObservation G t,actualObservation G (t+1))∈L :=
    List.mem_flatMap.mpr ⟨_,observationVertices_all _,List.mem_map.mpr ⟨_,observationVertices_all _,rfl⟩⟩
  exact hD _ hmem ⟨t,ht,rfl,rfl⟩

theorem actual_cofinal_tail_vertices (G : DFA K) :
    ∃ T : Nat, ∀ t, T≤t → ActualCofinalVertex G (actualObservation G t) := by
  obtain ⟨D,hD⟩ := actual_edge_tail_uniform G
  obtain ⟨T,hT⟩ := actual_long_pairs D
  refine ⟨T,?_⟩
  intro t ht
  exact (actual_cofinal_edge_vertices G (hD t
    (Nat.le_trans (Nat.le_of_lt hT) (actual_pairs_width_mono T t ht)))).1

/-- Actual recurrent edge path (not an arbitrary observation graph path). -/
inductive ActualCofinalPath (G : DFA K) : ActionTailVertex K → ActionTailVertex K → Prop
  | refl (a) : ActualCofinalPath G a a
  | cons {a b c} : ActualCofinalEdge G a b → ActualCofinalPath G b c → ActualCofinalPath G a c

theorem actual_segment_cofinal_path (G : DFA K) (D : Nat)
    (hD : ∀ t, D≤(actualWord t).pairs.length →
      ActualCofinalEdge G (actualObservation G t) (actualObservation G (t+1)))
    (t k : Nat) (ht : D≤(actualWord t).pairs.length) :
    ActualCofinalPath G (actualObservation G t) (actualObservation G (t+k)) := by
  induction k generalizing t with
  | zero => exact ActualCofinalPath.refl _
  | succ k ih =>
    have he : t+(k+1)=t+1+k := by omega
    rw [he]
    exact ActualCofinalPath.cons (hD t ht)
      (ih (t+1) (Nat.le_trans ht (link_pairs_mono (actual_link t))))

/-- Every pair of cofinally actual vertices is in the SAME mutually
    reachable region of the graph of cofinally ACTUAL edges. Uses
    unbounded actual widths, monotonicity and the exact uniform cutoff.
    In particular this does not identify WHICH cells occur cofinally. -/
theorem cofinal_actual_strongly_connected (G : DFA K)
    {a b : ActionTailVertex K} (ha : ActualCofinalVertex G a)
    (hb : ActualCofinalVertex G b) : ActualCofinalPath G a b := by
  obtain ⟨D,hD⟩ := actual_edge_tail_uniform G
  obtain ⟨t,ht,hat⟩ := ha D
  obtain ⟨u,hu,hbu⟩ := hb ((actualWord t).pairs.length+1)
  have htu : t≤u := by
    by_cases hh : t≤u
    · exact hh
    · have hle := actual_pairs_width_mono u t (by omega)
      omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le htu
  have hp := actual_segment_cofinal_path G D hD t k ht
  rw [hat,hbu] at hp
  exact hp

theorem actual_cofinal_nonempty_scc (G : DFA K) :
    ∃ a, ActualCofinalVertex G a ∧ ∀ b, ActualCofinalVertex G b →
      ActualCofinalPath G a b ∧ ActualCofinalPath G b a := by
  obtain ⟨a,ha⟩ := actual_cofinal_vertex_exists G
  exact ⟨a,ha,fun b hb => ⟨cofinal_actual_strongly_connected G ha hb,cofinal_actual_strongly_connected G hb ha⟩⟩

/-- An edge cofinal along actual orbit supplies original physical
    tail-edge witnesses at every B, not conversely. -/
theorem actual_cofinal_edge_physical (G : DFA K) {a b : ActionTailVertex K}
    (h : ActualCofinalEdge G a b) (B : Nat) : ActionTailEdge G B a b := by
  obtain ⟨t,ht,ha,hb⟩ := h B
  have hl := actual_link t
  obtain ⟨huq,huc,hur,hug⟩ := actualObservation_spec G t
  obtain ⟨hvq,hvc,hvr,hvg⟩ := actualObservation_spec G (t+1)
  rw [ha] at huq huc hur hug
  rw [hb] at hvq hvc hvr hvg
  exact ⟨actualWord t,actualWord (t+1),hl,ht,Nat.le_trans ht (link_pairs_mono hl),
    huq,huc,hvq,hvc,hur,hvr,hug,hvg⟩

theorem actual_cofinal_path_physical (G : DFA K) {a b : ActionTailVertex K}
    (h : ActualCofinalPath G a b) (B : Nat) : ActionTailPath G B a b := by
  induction h with
  | refl _ => exact ActionTailPath.refl _
  | cons he _ ih => exact ActionTailPath.cons (actual_cofinal_edge_physical G he B) ih

/-- Any cofinally ACTUAL source rejects the hypothesis of a physical
    tail path to a pointwise rejected target, for any factoring cutoff.
    The missing global task is to force an actual recurrent vertex
    (not just a finite actual occurrence) into such a bad region. -/
theorem cofinal_actual_cannot_reach_rejected (G : DFA K) (M : DFA J)
    (B : Nat) (hc : Closed M) (hs : M.accepts ⟨[7],some 18⟩)
    (hobs : TailActionRefines G M B)
    {a b : ActionTailVertex K} (ha : ActualCofinalVertex G a)
    (hp : ActionTailPath G B a b)
    (hb : ActionFiberRejected G M B b.1 b.2.1 b.2.2) : False := by
  have hr := action_reject_back_path G M B hc hs hobs hp hb
  obtain ⟨t,ht,hat⟩ := ha B
  obtain ⟨hq,huc,hur,hug⟩ := actualObservation_spec G t
  rw [hat] at hq huc hur hug
  exact hr (actualWord t) ht hq huc hur hug (actual_accepts_every M hc hs t)

#print axioms finite_monotone_tail
#print axioms actual_pairs_width_mono
#print axioms actualObservation
#print axioms actualObservation_spec
#print axioms observationVertices
#print axioms observationVertices_all
#print axioms ActualCofinalVertex
#print axioms ActualCofinalEdge
#print axioms actual_cofinal_vertex_exists
#print axioms actual_cofinal_edge_vertices
#print axioms actual_edge_tail_uniform
#print axioms actual_cofinal_tail_vertices
#print axioms ActualCofinalPath
#print axioms actual_segment_cofinal_path
#print axioms cofinal_actual_strongly_connected
#print axioms actual_cofinal_nonempty_scc
#print axioms actual_cofinal_edge_physical
#print axioms actual_cofinal_path_physical
#print axioms cofinal_actual_cannot_reach_rejected
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
