import P196.Boundaries.UniformCaps.UniformCapGluing.RightZeroDoubleCoherence
import P196.Boundaries.UniformCaps.UniformCapGluing.RightZeroTripleEncoding

/-! Two guarded endpoint-bit consequences of the actual two-zero cap rule.
The scalar classification is imported unchanged from RightZeroDoubleCoherence.
List splitting and actual-frame binding follow the checked RightZeroTripleApplication.
These clauses supplement the earlier single-zero pair and three-zero encodings. -/
namespace N76RightZeroDoubleEncoding
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightZeroDoubleCoherence
open N76RightZeroTripleCoherence P196Packet06InteriorEncoding
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem split_three (W : List Nat) (j : Nat) (hw : j+3≤W.length) :
    ∃ P T, W=P++coeff W j::coeff W (j+1)::coeff W (j+2)::T ∧ P.length=j := by
  have hl : 3≤(W.drop j).length := by simp only [List.length_drop]; omega
  obtain ⟨a,A,ha⟩ := List.exists_cons_of_length_pos (by omega : 0<(W.drop j).length)
  have hlA : 2≤A.length := by rw [ha,List.length_cons] at hl; omega
  obtain ⟨b,B,hb⟩ := List.exists_cons_of_length_pos (by omega : 0<A.length)
  have hlB : 1≤B.length := by rw [hb,List.length_cons] at hlA; omega
  obtain ⟨c,T,hc⟩ := List.exists_cons_of_length_pos (by omega : 0<B.length)
  have hd : W.drop j=a::b::c::T := by rw [ha,hb,hc]
  have h0 : coeff W j=a := by simp only [coeff,hd,List.headD_cons]
  have h1 : coeff W (j+1)=b := by
    simp only [coeff,List.drop_add_one_eq_tail_drop,hd,List.tail_cons,List.headD_cons]
  have h2 : coeff W (j+2)=c := by
    change coeff W ((j+1)+1)=c
    simp only [coeff,List.drop_add_one_eq_tail_drop,hd,List.tail_cons,List.headD_cons]
  refine ⟨W.take j,T,?_,List.length_take_of_le (by omega)⟩
  calc
    W = W.take j++W.drop j := (List.take_append_drop j W).symm
    _ = W.take j++coeff W j::coeff W (j+1)::coeff W (j+2)::T := by rw [hd,h0,h1,h2]

/-- Two actual consecutive zero target cells restrict the same source triple
at every eligible high-stationary original phase. The full Right228
hypothesis retains the original closing edge. The physical theorem retains
both outer carry restrictions; this coefficient-only consequence drops them,
never substitutes free ports. -/
theorem right228_high_stationary_zero_double
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat)
    (hH : Six.high t=true) (hM : Six.moving t=false)
    (hw : ∀ p : Fin 228, j+3≤(R p).length)
    (z1 : coeff (R (nextPhase t)) (j+1)=0)
    (z2 : coeff (R (nextPhase t)) (j+2)=0) :
    (coeff (R t) j=0 ∧ coeff (R t) (j+1)=0 ∧ coeff (R t) (j+2)=0) ∨
    (coeff (R t) j=9 ∧ coeff (R t) (j+1)=9 ∧ coeff (R t) (j+2)=9) ∨
    (coeff (R t) j=9 ∧ coeff (R t) (j+1)=10 ∧ coeff (R t) (j+2)=9) := by
  let tn := nextPhase t
  let f := tableFrame (t.val%76)
  let u := sixValue rotation t.val
  let v := sixValue rotation tn.val
  obtain ⟨P,T,hA,hP⟩ := split_three (R t) j (hw t)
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
  have hZ : ([u,u]++P).length+2<([v,v]++R tn).length := by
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
  have result := physical_high_stationary_zero_double f ([u,u]++P) T
    ([v,v]++R tn) (coeff (R t) j) (coeff (R t) (j+1)) (coeff (R t) (j+2))
    (sixCarry rotation t.val) (sixDigit rotation t.val) v hc0 hfhi gh gm hZ hz1 hz2
    (by simpa only [List.append_assoc] using edge)
  rcases result with hz | hn | he
  · exact Or.inl hz
  · exact Or.inr (Or.inl ⟨hn.1,hn.2.1,hn.2.2.1⟩)
  · exact Or.inr (Or.inr ⟨he.1,he.2.1,he.2.2.1⟩)

/-- Each of the two clauses excludes bit1 at one source endpoint.
The two target zero tests are guards, so the same original coefficients
and signed-map bits can be used without introducing auxiliary variables. -/
def capDoubleZeroEndClause (R : Nat → List Nat) (t : Fin 228) (j : Nat)
    (k : Fin 2) : Bool :=
  !(eqFiveBits (coeff (R (nextPhase t)) (j+1)) 0) ||
  !(eqFiveBits (coeff (R (nextPhase t)) (j+2)) 0) ||
  !((coeff (R t) (j+2*k.val)).testBit 1)

/-- The two doubly guarded endpoint-bit clauses hold for every actual
Right228 cap, every scalar rotation and every eligible high-stationary phase. -/
theorem right228_double_zero_end_clause
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat)
    (hH : Six.high t=true) (hM : Six.moving t=false)
    (hw : ∀ p : Fin 228, j+3≤(R p).length) (k : Fin 2) :
    capDoubleZeroEndClause R t j k=true := by
  have bound (p : Fin 228) (n : Nat) : coeff (R p) n≤18 :=
    right228_coefficient_le18 R rotation h p n
  have zero_of_guard (n : Nat)
      (hg : eqFiveBits (coeff (R (nextPhase t)) n) 0=true) :
      coeff (R (nextPhase t)) n=0 := by
    have he := eqFiveBits_exact
      (⟨coeff (R (nextPhase t)) n,by have hh := bound (nextPhase t) n; omega⟩ : Fin 32)
      (0 : Fin 32)
    change eqFiveBits (coeff (R (nextPhase t)) n) 0=
      decide (coeff (R (nextPhase t)) n=0) at he
    rw [he] at hg
    exact of_decide_eq_true hg
  unfold capDoubleZeroEndClause
  by_cases hg1 : eqFiveBits (coeff (R (nextPhase t)) (j+1)) 0=true
  · by_cases hg2 : eqFiveBits (coeff (R (nextPhase t)) (j+2)) 0=true
    · have result := right228_high_stationary_zero_double R rotation h t j hH hM hw
        (zero_of_guard (j+1) hg1) (zero_of_guard (j+2) hg2)
      have ends : Bool.not ((coeff (R t) j).testBit 1)=true ∧
          Bool.not ((coeff (R t) (j+2)).testBit 1)=true := by
        rcases result with hz | hn | he
        · rw [hz.1,hz.2.2]
          decide
        · rw [hn.1,hn.2.2]
          decide
        · rw [he.1,he.2.2]
          decide
      have hb : Bool.not ((coeff (R t) (j+2*k.val)).testBit 1)=true := by
        rcases k with ⟨k,hk⟩
        have hk' : k=0 ∨ k=1 := by omega
        rcases hk' with rfl | rfl
        · simpa only [Nat.mul_zero,Nat.add_zero] using ends.1
        · simpa only [Nat.mul_one] using ends.2
      simpa only [hg1,hg2,Bool.not_true,Bool.false_or] using hb
    · have hf : eqFiveBits (coeff (R (nextPhase t)) (j+2)) 0=false :=
        Bool.eq_false_iff.mpr hg2
      simp only [hf,Bool.not_false,Bool.or_true,Bool.true_or]
  · have hf : eqFiveBits (coeff (R (nextPhase t)) (j+1)) 0=false :=
      Bool.eq_false_iff.mpr hg1
    simp only [hf,Bool.not_false,Bool.true_or]

#print axioms right228_high_stationary_zero_double
#print axioms right228_double_zero_end_clause
end N76RightZeroDoubleEncoding
