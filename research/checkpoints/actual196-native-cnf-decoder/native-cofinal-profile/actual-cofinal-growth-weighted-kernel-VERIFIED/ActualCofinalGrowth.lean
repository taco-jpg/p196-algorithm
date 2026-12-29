import ActualCofinalKernelCriterion
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000
variable {J K : Nat}

/-- Exact pair-width growth of a physical observation edge. Only
    literal odd-center to no-center edges can have positive weight. -/
def observationDelta (a b : ActionTailVertex K) : Nat :=
  linkPairDelta (slotCenter a.1.2.val) (slotCenter b.1.2.val)

theorem actual_observation_delta (G : DFA K) (t : Nat) :
    (actualWord (t+1)).pairs.length=(actualWord t).pairs.length+
      observationDelta (actualObservation G t) (actualObservation G (t+1)) := by
  unfold observationDelta
  rw [←(actualObservation_spec G t).2.1,←(actualObservation_spec G (t+1)).2.1]
  exact link_pairs_delta (actual_link t)

/-- Weight counts exact pair growth, along cofinally ACTUAL edges. -/
inductive ActualGrowthPath (G : DFA K) : ActionTailVertex K → ActionTailVertex K → Nat → Prop
  | refl (a) : ActualGrowthPath G a a 0
  | cons {a b c n} : ActualCofinalEdge G a b → ActualGrowthPath G b c n →
      ActualGrowthPath G a c (observationDelta a b+n)

theorem actual_growth_segment (G : DFA K) (D : Nat)
    (hD : ∀ t, D≤(actualWord t).pairs.length →
      ActualCofinalEdge G (actualObservation G t) (actualObservation G (t+1)))
    (t k : Nat) (ht : D≤(actualWord t).pairs.length) :
    ActualGrowthPath G (actualObservation G t) (actualObservation G (t+k))
      ((actualWord (t+k)).pairs.length-(actualWord t).pairs.length) := by
  induction k generalizing t with
  | zero => simpa using ActualGrowthPath.refl (G:=G) (actualObservation G t)
  | succ k ih =>
    have he : t+(k+1)=t+1+k := by omega
    rw [he]
    have hmono := link_pairs_mono (actual_link t)
    have hstep := actual_observation_delta G t
    have hend := actual_pairs_width_mono (t+1) (t+1+k) (by omega)
    have hh := ActualGrowthPath.cons (hD t ht)
      (ih (t+1) (Nat.le_trans ht hmono))
    have hsum : observationDelta (actualObservation G t) (actualObservation G (t+1))+
        ((actualWord (t+1+k)).pairs.length-(actualWord (t+1)).pairs.length)=
        (actualWord (t+1+k)).pairs.length-(actualWord t).pairs.length := by omega
    exact hsum ▸ hh

/-- Each cofinally actual vertex has a closed recurrent walk of
    strictly positive EVEN weight. In fact the weight can exceed
    any prescribed bound. The witness is a true actual orbit segment
    beyond the uniform recurrence threshold, not a glued physical path. -/
theorem cofinal_vertex_unbounded_growth_walk (G : DFA K)
    {a : ActionTailVertex K} (ha : ActualCofinalVertex G a) (W : Nat) :
    ∃ n, W<n ∧ n%2=0 ∧ ActualGrowthPath G a a n := by
  obtain ⟨D,hD⟩ := actual_edge_tail_uniform G
  obtain ⟨t,ht,hat⟩ := ha D
  obtain ⟨u,hu,hau⟩ := ha ((actualWord t).pairs.length+W+1)
  have htu : t≤u := by
    by_cases hh : t≤u
    · exact hh
    · have hle := actual_pairs_width_mono u t (by omega)
      omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le htu
  have hp := actual_growth_segment G D hD t k ht
  rw [hat,hau] at hp
  have hpar := (actualObservation_spec G t).2.2.1
  have hpar' := (actualObservation_spec G (t+k)).2.2.1
  rw [hat] at hpar
  rw [hau] at hpar'
  exact ⟨_,by omega,by omega,hp⟩

/-- Physical rank obstruction: a potential nonincreasing on every
    original physical tail edge, with strict decrease whenever its
    pair width grows, must pay at least one per unit growth. -/
theorem actual_growth_path_potential (G : DFA K) (B : Nat)
    (P : ActionTailVertex K → Nat)
    (hP : ∀ a b, ActionTailEdge G B a b → P b+observationDelta a b≤P a)
    {a b : ActionTailVertex K} {n : Nat} (hp : ActualGrowthPath G a b n) :
    P b+n≤P a := by
  induction hp with
  | refl _ => omega
  | cons he _ ih =>
    have hh := hP _ _ (actual_cofinal_edge_physical G he B)
    omega

/-- A rank capable of paying each pair-growth unit cannot coexist
    with any cofinally actual vertex. Only edges inside the reachable
    allowed kernel need the rank inequality. -/
theorem no_original_growth_potential (M : DFA J)
    (P : ActionTailVertex J → Nat)
    (hP : ∀ a b, allowed hcProfile a.1=true → allowed hcProfile b.1=true →
      ActionTailEdge M 0 a b → P b+observationDelta a b≤P a) :
    Closed M → Safe M → ¬M.accepts ⟨[7],some 18⟩ := by
  intro hc hsafe hs
  obtain ⟨a,ha⟩ := actual_cofinal_vertex_exists M
  obtain ⟨n,hn,_,hp⟩ := cofinal_vertex_unbounded_growth_walk M ha (P a)
  have hbound : ∀ {x y k}, ActualGrowthPath M x y k →
      ActualCofinalVertex M x → P y+k≤P x := by
    intro x y k hpath
    induction hpath with
    | refl _ => intro _; omega
    | cons he _ ih =>
      intro hx
      have hxy := actual_cofinal_edge_vertices M he
      have h1 := arbitrary_dfa_actual_cofinal_kernel M hc hsafe hs hx (ActionTailPath.refl _)
      have h2 := arbitrary_dfa_actual_cofinal_kernel M hc hsafe hs hxy.2 (ActionTailPath.refl _)
      have hh := hP _ _ h1 h2 (actual_cofinal_edge_physical M he 0)
      have hi := ih hxy.2
      omega
  have hh := hbound hp ha
  omega

#print axioms observationDelta
#print axioms actual_observation_delta
#print axioms ActualGrowthPath
#print axioms actual_growth_segment
#print axioms cofinal_vertex_unbounded_growth_walk
#print axioms actual_growth_path_potential
#print axioms no_original_growth_potential
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
