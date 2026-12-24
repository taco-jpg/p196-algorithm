import P196.N228SpatialEightB.PrefixCertificates.Check

/-! Runtime reduction for the complete finite checker. A checked index
covers every previously established target prefix. Source chunks cover
the original source list exactly. Both optimizations imply the unchanged
rowCheckB proposition, retaining every coefficient and carry case. -/
namespace N228SpatialEightB.PrefixCertificates

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def priorCoverB (T : Labels) (I : PotentialTree) : Bool :=
  T.prior.all (fun p => decide (I.get (code p)=1))

def indexedEdgeB (r : Row) (k M : Nat) (S T : Labels) (I : PotentialTree)
    (A : List Nat) (z b : Nat) : Bool :=
  match step r (k+1) A z b with
  | none => true
  | some B =>
      if I.get (code (B.take k))=1 then
        decide (potential T B ≤ potential S A ∧
          (potential S A=M ∨ potential T B<potential S A))
      else true

def indexedNodeB (r : Row) (k M : Nat) (S T : Labels) (I : PotentialTree)
    (A : List Nat) : Bool :=
  decide (potential S A=M → A ∈ S.kept) &&
    (List.range 19).all (fun z =>
      (List.range 2).all (fun b => indexedEdgeB r k M S T I A z b))

def indexedRowB (r : Row) (k M : Nat) (S T : Labels) (I : PotentialTree) : Bool :=
  S.prior.all (fun p =>
    (List.range 19).all (fun a => indexedNodeB r k M S T I (p++[a])))

theorem indexedEdgeB_sound (r : Row) (k M : Nat) (S T : Labels)
    (I : PotentialTree) (hc : priorCoverB T I=true)
    (A : List Nat) (z b : Nat) (h : indexedEdgeB r k M S T I A z b=true) :
    edgeCheckB r k M S T A z b=true := by
  cases hs : step r (k+1) A z b with
  | none => simp only [edgeCheckB,hs]
  | some B =>
    by_cases hm : B.take k ∈ T.prior
    · have hi : I.get (code (B.take k))=1 :=
        of_decide_eq_true (List.all_eq_true.mp hc (B.take k) hm)
      simpa only [edgeCheckB,indexedEdgeB,hs,hm,hi,ite_true] using h
    · simp only [edgeCheckB,hs,hm,ite_false]

/-- The index may contain extra keys. The checked cover prevents it from
discarding any target allowed by the original prior-domain premise. -/
theorem indexedRowB_sound (r : Row) (k M : Nat) (S T : Labels)
    (I : PotentialTree) (hc : priorCoverB T I=true)
    (h : indexedRowB r k M S T I=true) : rowCheckB r k M S T=true := by
  apply List.all_eq_true.mpr
  intro p hp
  have h0 := List.all_eq_true.mp h p hp
  apply List.all_eq_true.mpr
  intro a ha
  have h1 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h0 a ha)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨h1.1,?_⟩
  apply List.all_eq_true.mpr
  intro z hz
  have h2 := List.all_eq_true.mp h1.2 z hz
  apply List.all_eq_true.mpr
  intro b hb
  exact indexedEdgeB_sound r k M S T I hc (p++[a]) z b
    (List.all_eq_true.mp h2 b hb)

def withPrior (S : Labels) (P : List (List Nat)) : Labels :=
  ⟨P,S.kept,S.values⟩

/-- Independently checked source blocks reconstruct the complete original
source universe. The potential and retained domain are unchanged. -/
theorem rowCheckB_of_chunks (r : Row) (k M : Nat) (S T : Labels)
    (parts : List (List (List Nat))) (hp : parts.flatten=S.prior)
    (h : ∀ P, P ∈ parts → rowCheckB r k M (withPrior S P) T=true) :
    rowCheckB r k M S T=true := by
  apply List.all_eq_true.mpr
  intro p hmem
  have hflat : p ∈ parts.flatten := by rw [hp]; exact hmem
  obtain ⟨P,hP,hpP⟩ := List.mem_flatten.mp hflat
  have hc := List.all_eq_true.mp (h P hP) p hpP
  simpa only [nodeCheckB,edgeCheckB,potential,withPrior] using hc

theorem indexed_chunks_sound (r : Row) (k M : Nat) (S T : Labels)
    (I : PotentialTree) (hc : priorCoverB T I=true)
    (parts : List (List (List Nat))) (hp : parts.flatten=S.prior)
    (h : ∀ P, P ∈ parts → indexedRowB r k M (withPrior S P) T I=true) :
    rowCheckB r k M S T=true := by
  apply rowCheckB_of_chunks r k M S T parts hp
  intro P hP
  exact indexedRowB_sound r k M (withPrior S P) T I hc (h P hP)

#print axioms indexedEdgeB_sound
#print axioms indexedRowB_sound
#print axioms rowCheckB_of_chunks
#print axioms indexed_chunks_sound
end N228SpatialEightB.PrefixCertificates
