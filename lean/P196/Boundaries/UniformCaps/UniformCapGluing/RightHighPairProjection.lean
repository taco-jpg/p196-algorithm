import P196.Boundaries.UniformCaps.UniformCapGluing.RightSpatialFifthCoherence
import P196.Boundaries.UniformCaps.UniformCapGluing.RightInteriorCoherenceApplication

/-! Complete two-cell high-frame projection, including either or both
coefficients equal to nine. This consumes the existing physical shifted
coefficient theorem and the existing actual-carry bound. It does not assume
that every local carry pair is realizable in a full cap. -/
namespace N76RightHighPairProjection
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def highPairValue (a q lo hi : Nat) : Nat :=
  (q+(a+lo)/10)%10+(a+(q+hi)/10)%10

def highPairOutputs (a q : Nat) : List Nat :=
  [highPairValue a q 0 0, highPairValue a q 0 1,
   highPairValue a q 1 0, highPairValue a q 1 1]

def HighPairAllowed (a q y : Nat) : Prop := y∈highPairOutputs a q

instance (a q y : Nat) : Decidable (HighPairAllowed a q y) := by
  unfold HighPairAllowed
  infer_instance

/-- The finite support relation projects possible carry pairs; it does not
assert realizability of complete caps. -/
def highPairTriples : List (Nat × Nat × Nat) :=
  (List.range 19).flatMap fun a =>
    (List.range 19).flatMap fun q =>
      ((List.range 19).filter fun y => decide (HighPairAllowed a q y)).map fun y => (a,q,y)

theorem high_pair_table_size : highPairTriples.length=399 := by
  decide +kernel

theorem high_pair_table_membership (a q y : Nat) :
    (a,q,y)∈highPairTriples ↔ a<19 ∧ q<19 ∧ y<19 ∧ HighPairAllowed a q y := by
  simp only [highPairTriples,List.mem_flatMap,List.mem_range,List.mem_map,
    List.mem_filter,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨a',ha',q',hq',y',⟨hy',hr⟩,rfl,rfl,rfl⟩
    exact ⟨ha',hq',hy',hr⟩
  · rintro ⟨ha,hq,hy,hr⟩
    exact ⟨a,ha,q,hq,y,⟨hy,hr⟩,rfl,rfl,rfl⟩

/-- Bound the actual prefix and suffix carries before eliminating them.
The accepted source, target, collars and exterior ports are unchanged. -/
theorem physical_high_pair_projection
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hl : l≤1) (hh : f.highIn≤1) (hH : f.highLeft0.length=1)
    (hn : P.length+1=f.targetLeft.length+n) (hz : n<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    HighPairAllowed a q (coeff Z n) := by
  have hP : bounded P := fun x hx => hcap.1 x (List.mem_append_left _ hx)
  have hT : bounded T.reverse := by
    intro x hx
    exact hcap.1 x (List.mem_append_right _ (by
      simp only [List.mem_cons]
      exact Or.inr (Or.inr (List.mem_reverse.mp hx))))
  have hlo := exit_bound P l hl hP
  have hhi := exit_bound T.reverse f.highIn hh hT
  have he := accepted_shifted_coefficient f P T Z a q l d v f.targetLeft.length n
    hH rfl hn hz hcap
  have hr : exitCarry (q::T).reverse f.highIn =
      (q+exitCarry T.reverse f.highIn)/10 := by
    rw [List.reverse_cons,exit_append]
    rfl
  rw [hr] at he
  have hlo' : exitCarry P l=0 ∨ exitCarry P l=1 := by omega
  have hhi' : exitCarry T.reverse f.highIn=0 ∨
      exitCarry T.reverse f.highIn=1 := by omega
  rcases hlo' with hlo'|hlo' <;> rcases hhi' with hhi'|hhi' <;>
    simp only [hlo',hhi'] at he <;>
    simp [HighPairAllowed,highPairOutputs,highPairValue,←he]

private theorem split_two (W : List Nat) (j : Nat) (hw : j+2≤W.length) :
    ∃ P T, W=P++coeff W j::coeff W (j+1)::T ∧ P.length=j := by
  have hj : j<W.length := by omega
  have hj1 : j+1<W.length := by omega
  have hd0 := List.drop_eq_getElem_cons hj
  have hd1 := List.drop_eq_getElem_cons hj1
  have h0 : coeff W j=W[j] := by simp only [coeff,hd0,List.headD_cons]
  have h1 : coeff W (j+1)=W[j+1] := by simp only [coeff,hd1,List.headD_cons]
  refine ⟨W.take j,W.drop (j+2),?_,List.length_take_of_le (by omega)⟩
  calc
    W=W.take j++W.drop j := (List.take_append_drop j W).symm
    _=W.take j++coeff W j::coeff W (j+1)::W.drop (j+2) := by
      rw [hd0,hd1,h0,h1]

/-- Every original228 high frame, moving or stationary, arbitrary scalar
rotation and possibly variable widths. The actual modulo228 successor and
full physical accepted cap, including its closing edge, remain hypotheses. -/
theorem right228_high_pair_projection
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat) (hH : Six.high t=true)
    (hw : ∀ p : Fin 228, j+2≤(R p).length) :
    HighPairAllowed (coeff (R t) j) (coeff (R t) (j+1))
      (coeff (R (nextPhase t)) (if Six.moving t then j else j+1)) := by
  let tn := nextPhase t
  let f := tableFrame (t.val%76)
  let u := sixValue rotation t.val
  let v := sixValue rotation tn.val
  obtain ⟨P,T,hA,hP⟩ := split_two (R t) j (hw t)
  have hfhi : f.highIn≤1 := (table_shape _ (Nat.mod_lt _ (by decide))).highIn
  have hc0 : sixCarry rotation t.val≤1 := by
    have hs := six_bound rotation t.val
    unfold sixCarry
    omega
  have gh : f.highLeft0.length=1 := by
    simpa [f,hH] using (original_prefix_geometry t).1
  have gm := (original_prefix_geometry t).2
  have edge := h t.val t.isLt
  change Accept (rightFrame f (sixCarry rotation t.val) (sixDigit rotation t.val) v)
    ([u,u]++R t) ([v,v]++R tn) at edge
  rw [hA] at edge
  have hPc : ([u,u]++P).length=j+2 := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  cases hm : Six.moving t with
  | false =>
      have gm0 : f.targetLeft.length=0 := by simpa [f,hm] using gm
      have hn : ([u,u]++P).length+1=f.targetLeft.length+(j+3) := by omega
      have hz : j+3<([v,v]++R tn).length := by
        have hh := hw tn
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have he := physical_high_pair_projection f ([u,u]++P) T ([v,v]++R tn)
        (coeff (R t) j) (coeff (R t) (j+1))
        (sixCarry rotation t.val) (sixDigit rotation t.val) v (j+3)
        hc0 hfhi gh hn hz (by simpa only [List.append_assoc] using edge)
      simpa only [hm,Bool.false_eq_true,if_false,coeff,List.cons_append,List.nil_append,
        List.drop_succ_cons] using he
  | true =>
      have gm1 : f.targetLeft.length=1 := by simpa [f,hm] using gm
      have hn : ([u,u]++P).length+1=f.targetLeft.length+(j+2) := by omega
      have hz : j+2<([v,v]++R tn).length := by
        have hh := hw tn
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have he := physical_high_pair_projection f ([u,u]++P) T ([v,v]++R tn)
        (coeff (R t) j) (coeff (R t) (j+1))
        (sixCarry rotation t.val) (sixDigit rotation t.val) v (j+2)
        hc0 hfhi gh hn hz (by simpa only [List.append_assoc] using edge)
      simpa only [hm,if_true,coeff,List.cons_append,List.nil_append,List.drop_succ_cons] using he

#print axioms high_pair_table_size
#print axioms high_pair_table_membership
#print axioms physical_high_pair_projection
#print axioms right228_high_pair_projection
end N76RightHighPairProjection
