import P196.Boundaries.UniformCaps.UniformCapGluing.RightAlignedParity
import P196.Boundaries.UniformCaps.UniformCapGluing.RightSpatialFifthCoherence

/-! Thin high-frame adapter. The coefficient extraction is the accepted
RightSpatialFifthCoherence.accepted_shifted_coefficient. Carry reset is the
accepted RightAlignedParity.non_nine_carry_reset. List splitting reuses
RightInteriorCoherenceApplication's method. No new scalar classification. -/
namespace N76RightShiftedNonNine
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightAlignedParity N76RightSpatialFifthCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem physical_shifted_non_nine
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hl : l≤1) (hh : f.highIn≤1) (hH : f.highLeft0.length=1)
    (hn : P.length+1=f.targetLeft.length+n) (hz : n<Z.length)
    (ha9 : a≠9) (hq9 : q≠9)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    coeff Z n=(q+a/10)%10+(a+q/10)%10 := by
  have ha : a≤18 := hcap.1 a (List.mem_append_right _ (by simp))
  have hq : q≤18 := hcap.1 q (List.mem_append_right _ (by simp))
  have hP : bounded P := fun x hx => hcap.1 x (List.mem_append_left _ hx)
  have hT : bounded T.reverse := by
    intro x hx
    exact hcap.1 x (List.mem_append_right _ (by
      simp only [List.mem_cons]
      exact Or.inr (Or.inr (List.mem_reverse.mp hx))))
  have hla := non_nine_carry_reset a (exitCarry P l) ha ha9 (exit_bound P l hl hP)
  have hrq := non_nine_carry_reset q (exitCarry T.reverse f.highIn) hq hq9
    (exit_bound T.reverse f.highIn hh hT)
  have hrq' : exitCarry (q::T).reverse f.highIn=q/10 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hrq
  have he := accepted_shifted_coefficient f P T Z a q l d v f.targetLeft.length n
    hH rfl hn hz hcap
  rw [hla,hrq'] at he
  exact he.symm

private theorem split_two (W : List Nat) (j : Nat) (hw : j+2≤W.length) :
    ∃ P T, W=P++coeff W j::coeff W (j+1)::T ∧ P.length=j := by
  have hl : 2≤(W.drop j).length := by simp only [List.length_drop]; omega
  obtain ⟨a,U,he⟩ := List.exists_cons_of_length_pos (by omega : 0<(W.drop j).length)
  have hu : 0<U.length := by rw [he,List.length_cons] at hl; omega
  obtain ⟨q,T,ht⟩ := List.exists_cons_of_length_pos hu
  have hd : W.drop j=a::q::T := by simpa only [ht] using he
  have ha : coeff W j=a := by simp only [coeff,hd,List.headD_cons]
  have hq : coeff W (j+1)=q := by
    simp only [coeff,List.drop_add_one_eq_tail_drop,hd,List.tail_cons,List.headD_cons]
  refine ⟨W.take j,T,?_,List.length_take_of_le (by omega)⟩
  calc
    W=W.take j++W.drop j := (List.take_append_drop j W).symm
    _=W.take j++coeff W j::coeff W (j+1)::T := by rw [hd,ha,hq]

/-- Every actual high frame, both moving and stationary, arbitrary scalar
rotation. The exact modulo228 successor and full physical cap remain. -/
theorem right228_high_non_nine_pair
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat) (hH : Six.high t=true)
    (hw : ∀ p : Fin 228, j+2≤(R p).length)
    (ha9 : coeff (R t) j≠9) (hq9 : coeff (R t) (j+1)≠9) :
    coeff (R (nextPhase t)) (if Six.moving t then j else j+1)=
      (coeff (R t) (j+1)+coeff (R t) j/10)%10+
      (coeff (R t) j+coeff (R t) (j+1)/10)%10 := by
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
      have he := physical_shifted_non_nine f ([u,u]++P) T ([v,v]++R tn)
        (coeff (R t) j) (coeff (R t) (j+1))
        (sixCarry rotation t.val) (sixDigit rotation t.val) v (j+3)
        hc0 hfhi gh hn hz ha9 hq9 (by simpa only [List.append_assoc] using edge)
      simpa only [hm,Bool.false_eq_true,if_false,coeff,List.cons_append,List.nil_append,
        List.drop_succ_cons] using he
  | true =>
      have gm1 : f.targetLeft.length=1 := by simpa [f,hm] using gm
      have hn : ([u,u]++P).length+1=f.targetLeft.length+(j+2) := by omega
      have hz : j+2<([v,v]++R tn).length := by
        have hh := hw tn
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have he := physical_shifted_non_nine f ([u,u]++P) T ([v,v]++R tn)
        (coeff (R t) j) (coeff (R t) (j+1))
        (sixCarry rotation t.val) (sixDigit rotation t.val) v (j+2)
        hc0 hfhi gh hn hz ha9 hq9 (by simpa only [List.append_assoc] using edge)
      simpa only [hm,if_true,coeff,List.cons_append,List.nil_append,List.drop_succ_cons] using he

#print axioms physical_shifted_non_nine
#print axioms right228_high_non_nine_pair
end N76RightShiftedNonNine
