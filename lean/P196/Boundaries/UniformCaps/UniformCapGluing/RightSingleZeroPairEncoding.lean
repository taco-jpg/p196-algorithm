import P196.Boundaries.UniformCaps.UniformCapGluing.RightZeroTripleEncoding

/-! A single actual high-stationary target zero constrains its adjacent
source pair. This imports the checked shared-carry theorem unchanged;
the two-cell split reuses the existing actual-cap application pattern. -/
namespace N76RightSingleZeroPairEncoding
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightZeroTripleCoherence
open P196Packet06InteriorEncoding
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem split_pair (W : List Nat) (j : Nat) (hw : j+2≤W.length) :
    ∃ P T, W=P++coeff W j::coeff W (j+1)::T ∧ P.length=j := by
  have hl : 2≤(W.drop j).length := by simp only [List.length_drop]; omega
  obtain ⟨a,A,ha⟩ := List.exists_cons_of_length_pos (by omega : 0<(W.drop j).length)
  have hlA : 0<A.length := by
    rw [ha,List.length_cons] at hl
    omega
  obtain ⟨q,T,hq⟩ := List.exists_cons_of_length_pos hlA
  have hd : W.drop j=a::q::T := by rw [ha,hq]
  have h0 : coeff W j=a := by simp only [coeff,hd,List.headD_cons]
  have h1 : coeff W (j+1)=q := by
    simp only [coeff,List.drop_add_one_eq_tail_drop,hd,List.tail_cons,List.headD_cons]
  refine ⟨W.take j,T,?_,List.length_take_of_le (by omega)⟩
  calc
    W = W.take j++W.drop j := (List.take_append_drop j W).symm
    _ = W.take j++coeff W j::coeff W (j+1)::T := by rw [hd,h0,h1]

/-- One zero at free target index j+1 restricts the SAME source pair at
j,j+1. The actual collars, both inlets, physical crop and seam are retained.
Every scalar rotation is permitted; no other target zero is assumed. -/
theorem right228_high_stationary_zero_pair
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat)
    (hH : Six.high t=true) (hM : Six.moving t=false)
    (hw : ∀ p : Fin 228, j+2≤(R p).length)
    (hz : coeff (R (nextPhase t)) (j+1)=0) :
    HighZeroPair (coeff (R t) j) (coeff (R t) (j+1)) := by
  let tn := nextPhase t
  let f := tableFrame (t.val%76)
  let u := sixValue rotation t.val
  let v := sixValue rotation tn.val
  obtain ⟨P,T,hA,hP⟩ := split_pair (R t) j (hw t)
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
  have hZ : ([u,u]++P).length+1<([v,v]++R tn).length := by
    rw [hPc]
    have hh := hw tn
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hzero : coeff ([v,v]++R tn) (([u,u]++P).length+1)=0 := by
    rw [hPc]
    exact hz
  exact high_stationary_zero_source_pair f ([u,u]++P) T ([v,v]++R tn)
    (coeff (R t) j) (coeff (R t) (j+1))
    (sixCarry rotation t.val) (sixDigit rotation t.val) v hc0 hfhi gh gm hZ hzero
    (by simpa only [List.append_assoc] using edge)

/-- Fifteen clauses encode the four pairs on bounded five-bit coefficients.
Each cell lies in {0,9,10}; their nonzero flags agree; (10,10) is excluded. -/
def pairClause (a q : Nat) (k : Fin 15) : Bool :=
  match k.val with
  | 0 => !(a.testBit 4)
  | 1 => !(a.testBit 2)
  | 2 => !(a.testBit 3) || a.testBit 0 || a.testBit 1
  | 3 => a.testBit 3 || !(a.testBit 0)
  | 4 => a.testBit 3 || !(a.testBit 1)
  | 5 => !(a.testBit 0) || !(a.testBit 1)
  | 6 => !(q.testBit 4)
  | 7 => !(q.testBit 2)
  | 8 => !(q.testBit 3) || q.testBit 0 || q.testBit 1
  | 9 => q.testBit 3 || !(q.testBit 0)
  | 10 => q.testBit 3 || !(q.testBit 1)
  | 11 => !(q.testBit 0) || !(q.testBit 1)
  | 12 => !(a.testBit 3) || q.testBit 3
  | 13 => a.testBit 3 || !(q.testBit 3)
  | _ => !(a.testBit 1) || !(q.testBit 1)

theorem pairClause_exact : ∀ a q : Fin 19,
    (∀ k : Fin 15, pairClause a.val q.val k=true) ↔ HighZeroPair a.val q.val := by
  unfold HighZeroPair
  decide +kernel

def capSingleZeroPairClause (R : Nat → List Nat) (t : Fin 228) (j : Nat)
    (k : Fin 15) : Bool :=
  !(eqFiveBits (coeff (R (nextPhase t)) (j+1)) 0) ||
  pairClause (coeff (R t) j) (coeff (R t) (j+1)) k

/-- A necessary original228 Boolean clause at every eligible source pair
of every actual high-stationary phase. Bounds come from actual acceptance. -/
theorem right228_single_zero_pair_clause
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat)
    (hH : Six.high t=true) (hM : Six.moving t=false)
    (hw : ∀ p : Fin 228, j+2≤(R p).length) (k : Fin 15) :
    capSingleZeroPairClause R t j k=true := by
  have bound (p : Fin 228) (n : Nat) : coeff (R p) n≤18 :=
    right228_coefficient_le18 R rotation h p n
  unfold capSingleZeroPairClause
  by_cases hg : eqFiveBits (coeff (R (nextPhase t)) (j+1)) 0=true
  · have hg0 := hg
    have he := eqFiveBits_exact
      (⟨coeff (R (nextPhase t)) (j+1),by have hh := bound (nextPhase t) (j+1); omega⟩ : Fin 32)
      (0 : Fin 32)
    change eqFiveBits (coeff (R (nextPhase t)) (j+1)) 0=
      decide (coeff (R (nextPhase t)) (j+1)=0) at he
    rw [he] at hg
    have hz : coeff (R (nextPhase t)) (j+1)=0 := of_decide_eq_true hg
    have hp := right228_high_stationary_zero_pair R rotation h t j hH hM hw hz
    have hc := (pairClause_exact
      (⟨coeff (R t) j,by have hh := bound t j; omega⟩ : Fin 19)
      (⟨coeff (R t) (j+1),by have hh := bound t (j+1); omega⟩ : Fin 19)).mpr hp k
    simpa only [hg0,Bool.not_true,Bool.false_or] using hc
  · have hf : eqFiveBits (coeff (R (nextPhase t)) (j+1)) 0=false :=
      Bool.eq_false_iff.mpr hg
    simp only [hf,Bool.not_false,Bool.true_or]

#print axioms right228_high_stationary_zero_pair
#print axioms pairClause_exact
#print axioms right228_single_zero_pair_clause
end N76RightSingleZeroPairEncoding
