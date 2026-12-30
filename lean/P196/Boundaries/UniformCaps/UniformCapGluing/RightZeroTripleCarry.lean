import P196.Boundaries.UniformCaps.UniformCapGluing.RightZeroTripleApplication

/-! Carry-aware zero-triple consequences. Existing d91 list and actual-frame
boilerplate is credited and reused. The checked0ec arithmetic is unchanged. -/
namespace N76RightZeroTripleCoherence
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def actualPrefixCarry (R : Nat → List Nat) (rotation : Nat) (t : Fin 228)
    (j : Nat) : Nat :=
  exitCarry ([sixValue rotation t.val,sixValue rotation t.val]++(R t).take j)
    (sixCarry rotation t.val)

def actualSuffixCarry (R : Nat → List Nat) (t : Fin 228) (j : Nat) : Nat :=
  exitCarry ((R t).drop (j+4)).reverse (tableFrame (t.val%76)).highIn

/-- Reused from the checked RightSpatialFifthApplication split_four helper. -/
private theorem split_four_ports (W : List Nat) (j : Nat) (hw : j+4≤W.length) :
    ∃ P T, W=P++coeff W j::coeff W (j+1)::coeff W (j+2)::coeff W (j+3)::T ∧
      P.length=j ∧ P=W.take j ∧ T=W.drop (j+4) := by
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
  have ht : W.drop (j+4)=T := by
    change W.drop ((((j+1)+1)+1)+1)=T
    simp only [List.drop_add_one_eq_tail_drop,hd,List.tail_cons]
  refine ⟨W.take j,T,?_,List.length_take_of_le (by omega),rfl,ht.symm⟩
  calc
    W = W.take j++W.drop j := (List.take_append_drop j W).symm
    _ = W.take j++coeff W j::coeff W (j+1)::coeff W (j+2)::coeff W (j+3)::T := by
      rw [hd,h0,h1,h2,h3]

private theorem uniform_four_ports (W : List Nat) (j v : Nat)
    (h0 : coeff W j=v) (h1 : coeff W (j+1)=v)
    (h2 : coeff W (j+2)=v) (h3 : coeff W (j+3)=v) :
    ∀ i : Fin 4, coeff W (j+i.val)=v := by
  rw [Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_two]
  exact ⟨h0,h1,h2,h3⟩

private theorem prefix_carry_bound (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) (t : Fin 228) (j : Nat) :
    actualPrefixCarry R rotation t j≤1 := by
  have hb : bounded
      ([sixValue rotation t.val,sixValue rotation t.val]++(R t).take j) := by
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact (h t.val t.isLt).1 a (List.mem_append_left _ ha)
    · exact (h t.val t.isLt).1 a
        (List.mem_append_right _ (List.mem_of_mem_take ha))
  have hc0 : sixCarry rotation t.val≤1 := by
    have hs := six_bound rotation t.val
    unfold sixCarry
    omega
  exact exit_bound _ _ hc0 hb

/-- The all-nine alternative keeps both actual outer normalization carries.
The prefix includes both actual collar cells and the suffix is the actual drop.
The table flags, scalar rotation and original nextPhase target are retained. -/
theorem right228_high_stationary_zero_triple_ports
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat)
    (hH : Six.high t=true) (hM : Six.moving t=false)
    (hw : ∀ p : Fin 228, j+4≤(R p).length)
    (z1 : coeff (R (nextPhase t)) (j+1)=0)
    (z2 : coeff (R (nextPhase t)) (j+2)=0)
    (z3 : coeff (R (nextPhase t)) (j+3)=0) :
    (∀ i : Fin 4, coeff (R t) (j+i.val)=0) ∨
    ((∀ i : Fin 4, coeff (R t) (j+i.val)=9) ∧
      actualPrefixCarry R rotation t j=1 ∧ actualSuffixCarry R t j=1) := by
  let tn := nextPhase t
  let f := tableFrame (t.val%76)
  let u := sixValue rotation t.val
  let v := sixValue rotation tn.val
  obtain ⟨P,T,hA,hP,hPre,hTail⟩ := split_four_ports (R t) j (hw t)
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
  · exact Or.inl (uniform_four_ports (R t) j 0 hz.1 hz.2.1 hz.2.2.1 hz.2.2.2)
  · refine Or.inr ⟨uniform_four_ports (R t) j 9 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1,?_,?_⟩
    · simpa only [actualPrefixCarry,hPre,u] using hn.2.2.2.2.1
    · simpa only [actualSuffixCarry,hTail,f] using hn.2.2.2.2.2


/-- A source coefficient at most8 immediately before the four-cell block
kills its low normalization carry and excludes the all-nine alternative. -/
theorem right228_zero_triple_after_small
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat)
    (hH : Six.high t=true) (hM : Six.moving t=false)
    (hw : ∀ p : Fin 228, j+5≤(R p).length)
    (hsmall : coeff (R t) j≤8)
    (z1 : coeff (R (nextPhase t)) (j+2)=0)
    (z2 : coeff (R (nextPhase t)) (j+3)=0)
    (z3 : coeff (R (nextPhase t)) (j+4)=0) :
    ∀ i : Fin 4, coeff (R t) (j+1+i.val)=0 := by
  have hw' : ∀ p : Fin 228, (j+1)+4≤(R p).length := by
    intro p
    have hh := hw p
    omega
  have result := right228_high_stationary_zero_triple_ports R rotation h t (j+1)
    hH hM hw' z1 z2 z3
  have hpos : 0<((R t).drop j).length := by
    have hh := hw t
    simp only [List.length_drop]
    omega
  obtain ⟨a,T,hd⟩ := List.exists_cons_of_length_pos hpos
  have ha : a≤8 := by simpa only [coeff,hd,List.headD_cons] using hsmall
  have hTake : (R t).take (j+1)=(R t).take j++[a] := by
    rw [List.take_add (l:=R t) (i:=j) (j:=1)]
    simp only [hd,List.take_succ_cons,List.take_zero]
  have hc := prefix_carry_bound R rotation h t j
  have hz : actualPrefixCarry R rotation t (j+1)=0 := by
    unfold actualPrefixCarry
    rw [hTake,←List.append_assoc,exit_append]
    change (a+actualPrefixCarry R rotation t j)/10=0
    omega
  rcases result with hzero|hnine
  · exact hzero
  · have hp := hnine.2.1
    omega

/-- A source coefficient at most8 immediately after the four-cell block
kills its reverse normalization carry and excludes all-nine. -/
theorem right228_zero_triple_before_small
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat)
    (hH : Six.high t=true) (hM : Six.moving t=false)
    (hw : ∀ p : Fin 228, j+5≤(R p).length)
    (hsmall : coeff (R t) (j+4)≤8)
    (z1 : coeff (R (nextPhase t)) (j+1)=0)
    (z2 : coeff (R (nextPhase t)) (j+2)=0)
    (z3 : coeff (R (nextPhase t)) (j+3)=0) :
    ∀ i : Fin 4, coeff (R t) (j+i.val)=0 := by
  have hw' : ∀ p : Fin 228, j+4≤(R p).length := by
    intro p
    have hh := hw p
    omega
  have result := right228_high_stationary_zero_triple_ports R rotation h t j
    hH hM hw' z1 z2 z3
  have hpos : 0<((R t).drop (j+4)).length := by
    have hh := hw t
    simp only [List.length_drop]
    omega
  obtain ⟨a,T,hd⟩ := List.exists_cons_of_length_pos hpos
  have ha : a≤8 := by simpa only [coeff,hd,List.headD_cons] using hsmall
  have hb : bounded T.reverse := by
    intro x hx
    have hm : x∈(R t).drop (j+4) := by
      rw [hd]
      exact List.mem_cons_of_mem a (List.mem_reverse.mp hx)
    exact (h t.val t.isLt).1 x (List.mem_append_right _ (List.mem_of_mem_drop hm))
  have hfhi : (tableFrame (t.val%76)).highIn≤1 :=
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn
  have hc := exit_bound T.reverse (tableFrame (t.val%76)).highIn hfhi hb
  have hz : actualSuffixCarry R t j=0 := by
    unfold actualSuffixCarry
    rw [hd,List.reverse_cons,exit_append]
    change (a+exitCarry T.reverse (tableFrame (t.val%76)).highIn)/10=0
    omega
  rcases result with hzero|hnine
  · exact hzero
  · have hp := hnine.2.2
    omega

/-- The actual small collar rules out all-nine at the free-cap head. -/
theorem right228_leading_zero_triple_small_collar
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228)
    (hH : Six.high t=true) (hM : Six.moving t=false)
    (hw : ∀ p : Fin 228, 4≤(R p).length)
    (hsmall : sixValue rotation t.val≤8)
    (z1 : coeff (R (nextPhase t)) 1=0)
    (z2 : coeff (R (nextPhase t)) 2=0)
    (z3 : coeff (R (nextPhase t)) 3=0) :
    ∀ i : Fin 4, coeff (R t) i.val=0 := by
  have result := right228_high_stationary_zero_triple_ports R rotation h t 0
    hH hM hw z1 z2 z3
  have hz : actualPrefixCarry R rotation t 0=0 := by
    simp only [actualPrefixCarry,List.take_zero,List.append_nil,exitCarry,sixCarry]
    omega
  rcases result with hzero|hnine
  · simpa only [Nat.zero_add] using hzero
  · have hp := hnine.2.1
    omega

#print axioms right228_high_stationary_zero_triple_ports
#print axioms right228_zero_triple_after_small
#print axioms right228_zero_triple_before_small
#print axioms right228_leading_zero_triple_small_collar
end N76RightZeroTripleCoherence
