import P196.Boundaries.UniformCaps.UniformCapGluing.RightZeroTripleCoherence
import P196.Boundaries.UniformCaps.UniformCapGluing.RightSpatialFifthApplication

/-! Actual original228 cap application of the checked zero-run restriction.
The four-cell list split and source bound reuse already checked application
and reflection boilerplate; the scalar/physical result is imported unchanged. -/
namespace N76RightZeroTripleCoherence
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Reused from the checked RightSpatialFifthApplication split_four helper. -/
private theorem split_four (W : List Nat) (j : Nat) (hw : j+4≤W.length) :
    ∃ P T, W=P++coeff W j::coeff W (j+1)::coeff W (j+2)::coeff W (j+3)::T ∧
      P.length=j := by
  have hl : 4≤(W.drop j).length := by simp only [List.length_drop]; omega
  obtain ⟨a,A,ha⟩ := List.exists_cons_of_length_pos (by omega : 0<(W.drop j).length)
  have hlA : 3≤A.length := by rw [ha,List.length_cons] at hl; omega
  obtain ⟨b,B,hb⟩ := List.exists_cons_of_length_pos (by omega : 0<A.length)
  have hlB : 2≤B.length := by rw [hb,List.length_cons] at hlA; omega
  obtain ⟨c,C,hc⟩ := List.exists_cons_of_length_pos (by omega : 0<B.length)
  have hlC : 1≤C.length := by rw [hc,List.length_cons] at hlB; omega
  obtain ⟨q,T,hq⟩ := List.exists_cons_of_length_pos (by omega : 0<C.length)
  have hd : W.drop j=a::b::c::q::T := by rw [ha,hb,hc,hq]
  have h0 : coeff W j=a := by simp only [coeff,hd,List.headD_cons]
  have h1 : coeff W (j+1)=b := by
    simp only [coeff,List.drop_add_one_eq_tail_drop,hd,List.tail_cons,List.headD_cons]
  have h2 : coeff W (j+2)=c := by
    change coeff W ((j+1)+1)=c
    simp only [coeff,List.drop_add_one_eq_tail_drop,hd,List.tail_cons,List.headD_cons]
  have h3 : coeff W (j+3)=q := by
    change coeff W (((j+1)+1)+1)=q
    simp only [coeff,List.drop_add_one_eq_tail_drop,hd,List.tail_cons,List.headD_cons]
  refine ⟨W.take j,T,?_,List.length_take_of_le (by omega)⟩
  calc
    W = W.take j++W.drop j := (List.take_append_drop j W).symm
    _ = W.take j++coeff W j::coeff W (j+1)::coeff W (j+2)::coeff W (j+3)::T := by
      rw [hd,h0,h1,h2,h3]

/-- Public reuse of the checked reflection bound, directly from actual
accepted source boundedness; no independent coefficient-domain premise. -/
theorem right228_coefficient_le18 (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) (t : Fin 228) (k : Nat) : coeff (R t) k≤18 := by
  have hb : bounded (R t) := by
    intro a ha
    exact (h t.val t.isLt).1 a (List.mem_append_right _ ha)
  cases hd : (R t).drop k with
  | nil => simp only [coeff,hd,List.headD_nil]; omega
  | cons a T =>
    have ha : a∈(R t).drop k := by rw [hd]; simp
    have hh := hb a (List.mem_of_mem_drop ha)
    simpa only [coeff,hd,List.headD_cons] using hh

private theorem uniform_four (W : List Nat) (j v : Nat)
    (h0 : coeff W j=v) (h1 : coeff W (j+1)=v)
    (h2 : coeff W (j+2)=v) (h3 : coeff W (j+3)=v) :
    ∀ i : Fin 4, coeff W (j+i.val)=v := by
  rw [Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_two]
  exact ⟨h0,h1,h2,h3⟩

/-- At every actual high-stationary original phase and scalar rotation,
three target free-cap zeros force the four aligned source free-cap cells
to be uniformly zero or uniformly nine. The target remains nextPhase t. -/
theorem right228_high_stationary_zero_triple
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat)
    (hH : Six.high t=true) (hM : Six.moving t=false)
    (hw : ∀ p : Fin 228, j+4≤(R p).length)
    (z1 : coeff (R (nextPhase t)) (j+1)=0)
    (z2 : coeff (R (nextPhase t)) (j+2)=0)
    (z3 : coeff (R (nextPhase t)) (j+3)=0) :
    (∀ i : Fin 4, coeff (R t) (j+i.val)=0) ∨
    (∀ i : Fin 4, coeff (R t) (j+i.val)=9) := by
  let tn := nextPhase t
  let f := tableFrame (t.val%76)
  let u := sixValue rotation t.val
  let v := sixValue rotation tn.val
  obtain ⟨P,T,hA,hP⟩ := split_four (R t) j (hw t)
  have hfhi : f.highIn≤1 := (table_shape _ (Nat.mod_lt _ (by decide))).highIn
  have hc0 : sixCarry rotation t.val≤1 := by
    have hs := six_bound rotation t.val
    unfold sixCarry
    omega
  have gh : f.highLeft0.length=1 := by
    simpa [f,hH] using (original_prefix_geometry t).1
  have gm : f.targetLeft.length=0 := by
    simpa [f,hM] using (original_prefix_geometry t).2
  have edge := h t.val t.isLt
  change Accept (rightFrame f (sixCarry rotation t.val) (sixDigit rotation t.val) v)
    ([u,u]++R t) ([v,v]++R tn) at edge
  rw [hA] at edge
  have hPc : ([u,u]++P).length=j+2 := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hZ : ([u,u]++P).length+3<([v,v]++R tn).length := by
    rw [hPc]
    have hh := hw tn
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hz1 : coeff ([v,v]++R tn) (([u,u]++P).length+1)=0 := by
    rw [hPc]
    exact z1
  have hz2 : coeff ([v,v]++R tn) (([u,u]++P).length+2)=0 := by
    rw [hPc]
    exact z2
  have hz3 : coeff ([v,v]++R tn) (([u,u]++P).length+3)=0 := by
    rw [hPc]
    exact z3
  have result := physical_high_stationary_zero_triple f ([u,u]++P) T
    ([v,v]++R tn) (coeff (R t) j) (coeff (R t) (j+1))
    (coeff (R t) (j+2)) (coeff (R t) (j+3))
    (sixCarry rotation t.val) (sixDigit rotation t.val) v
    hc0 hfhi gh gm hZ hz1 hz2 hz3
    (by simpa only [List.append_assoc] using edge)
  rcases result with hz|hn
  · exact Or.inl (uniform_four (R t) j 0 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2)
  · exact Or.inr (uniform_four (R t) j 9 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1)

#print axioms right228_coefficient_le18
#print axioms right228_high_stationary_zero_triple
end N76RightZeroTripleCoherence
