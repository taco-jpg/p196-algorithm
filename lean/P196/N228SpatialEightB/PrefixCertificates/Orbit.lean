import P196.N228SpatialEightB.PrefixCertificates.Physical
import P196.N228SpatialEightB.PrefixOrbit
import P196.PaperAdjacentOnes.Spatial

/-! Consume a finite potential certificate on the actual closed228 trace.
The established closed_rank_equal theorem supplies the cyclic argument;
there is no new pruning or graph-theoretic assumption. -/
namespace N228SpatialEightB.PrefixCertificates
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- A checked level raises verified literal-prefix membership by one.
The omitted next coefficient is present because the root width is at
least k+2. All228 physical rows are kept distinct throughout. -/
theorem prefix_level_membership (R : Nat → List Nat) (s k M : Nat)
    (labels : Nat → Labels) (hcap : RightCaps228 R s)
    (hw : k+2≤(R 0).length)
    (hprev : ∀ t, t<228 → (R t).take k ∈ (labels t).prior)
    (hcheck : ∀ t, t<228 → rowCheckB (actualRow t s) k M
      (labels t) (labels ((t+1)%228))=true) :
    ∀ t, t<228 → (R t).take (k+1) ∈ (labels t).kept := by
  have hstates := rightCaps228_prefix_states R s (k+1) hcap (by omega)
  have hedges := rightCaps228_prefix_edges R s (k+1) hcap (by omega)
  have hlocal : ∀ t, t<228 →
      potential (labels ((t+1)%228)) ((R ((t+1)%228)).take (k+1)) ≤
        potential (labels t) ((R t).take (k+1)) ∧
      (potential (labels t) ((R t).take (k+1))=M ∨
        potential (labels ((t+1)%228)) ((R ((t+1)%228)).take (k+1)) <
          potential (labels t) ((R t).take (k+1))) ∧
      (potential (labels t) ((R t).take (k+1))=M →
        (R t).take (k+1) ∈ (labels t).kept) := by
    intro t ht
    have hlen := (hstates t ht).1
    have hlt : k<(R t).length := by
      simp only [List.length_take] at hlen
      omega
    have hbound : (R t)[k]≤18 :=
      (hcap t ht).1 _ (List.mem_append_right _ (List.getElem_mem hlt))
    let a : Fin 19 := ⟨(R t)[k],by omega⟩
    have ha : (R t).take (k+1)=(R t).take k++[a.val] := by
      exact List.take_succ_eq_append_getElem hlt
    have he := hedges t ht
    rw [ha] at he
    have htprev : ((R ((t+1)%228)).take (k+1)).take k ∈
        (labels ((t+1)%228)).prior := by
      simpa only [List.take_take,Nat.min_eq_left (Nat.le_succ k)] using
        hprev ((t+1)%228) (Nat.mod_lt _ (by decide))
    have hc := rightPrefixEdge_checked t s k M (labels t) (labels ((t+1)%228))
      (hcheck t ht) ((R t).take k) (hprev t ht) a
      ((R ((t+1)%228)).take (k+1)) htprev he
    simpa only [← ha] using hc
  let f : Nat → Nat := fun t =>
    potential (labels (t%228)) ((R (t%228)).take (k+1))
  have hclosed : f 228=f 0 := by simp only [f,Nat.mod_self,Nat.zero_mod]
  have hmono : ∀ t, t<228 → f (t+1)≤f t := by
    intro t ht
    simpa only [f,Nat.mod_eq_of_lt ht] using (hlocal t ht).1
  intro t ht
  have heq := P196.PaperAdjacentOnes.closed_rank_equal 228 f hclosed hmono t ht
  have heq' : potential (labels ((t+1)%228)) ((R ((t+1)%228)).take (k+1))=
      potential (labels t) ((R t).take (k+1)) := by
    simpa only [f,Nat.mod_eq_of_lt ht] using heq
  have hc := hlocal t ht
  apply hc.2.2
  rcases hc.2.1 with hp|hp
  · exact hp
  · omega

#print axioms prefix_level_membership
end N228SpatialEightB.PrefixCertificates
