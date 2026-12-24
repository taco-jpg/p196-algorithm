import P196.Boundaries.UniformCaps.UniformCapGluing.RightInteriorCoherenceApplication
import P196.Boundaries.UniformCaps.UniformCapGluing.RightSpatialFifthCoherence

/-! Actual low-frame images of nine and adjacent nine cells. The existing
accepted_aligned_pair supplies both physical coefficients at once. This is
a thin original Right228 adapter, with actual exterior carries retained. -/
namespace N76RightLowNineCells
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem physical_low_nine_cells
    (f : CapFrame) (P T Z : List Nat) (q l d v n : Nat)
    (hl : l≤1) (hh : f.highIn≤1) (hH : f.highLeft0.length=0)
    (hn : P.length=f.targetLeft.length+n) (hz : n+1<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++9::q::T) Z) :
    (coeff Z n=0 ∨ coeff Z n=9 ∨ coeff Z n=18) ∧
      (q=9 → coeff Z n=coeff Z (n+1)) := by
  have hP : bounded P := fun x hx => hcap.1 x (List.mem_append_left _ hx)
  have hQT : bounded (q::T).reverse := fun x hx => hcap.1 x
    (List.mem_append_right _ (List.mem_cons_of_mem 9 (List.mem_reverse.mp hx)))
  have hpl := exit_bound P l hl hP
  have hqr := exit_bound (q::T).reverse f.highIn hh hQT
  obtain ⟨e0,e1⟩ := accepted_aligned_pair f P T Z 9 q l d v f.targetLeft.length n
    hH rfl hn hz hcap
  constructor
  · omega
  · intro hq
    subst q
    have hT : bounded T.reverse := fun x hx => hcap.1 x (by simp [List.mem_reverse.mp hx])
    have htr := exit_bound T.reverse f.highIn hh hT
    have hp : (9+exitCarry P l)/10=exitCarry P l := by omega
    have hr : exitCarry (9::T).reverse f.highIn=exitCarry T.reverse f.highIn := by
      simp only [List.reverse_cons,exit_append,exitCarry]
      omega
    rw [hr] at e0
    rw [hp] at e1
    exact e0.symm.trans e1

/- Existing list-splitting proof from RightShiftedNonNine. -/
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

/-- A source nine has image in {0,9,18}; an adjacent source nine has the
same image. This uses the full original low-frame transition. -/
theorem right228_low_nine_cells
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat) (hH : Six.high t=false)
    (hw : ∀ p : Fin 228, j+3≤(R p).length) (h9 : coeff (R t) (j+1)=9) :
    (coeff (R (nextPhase t)) (if Six.moving t then j else j+1)=0 ∨
      coeff (R (nextPhase t)) (if Six.moving t then j else j+1)=9 ∨
      coeff (R (nextPhase t)) (if Six.moving t then j else j+1)=18) ∧
    (coeff (R t) (j+2)=9 →
      coeff (R (nextPhase t)) (if Six.moving t then j else j+1)=
      coeff (R (nextPhase t)) (if Six.moving t then j+1 else j+2)) := by
  let tn := nextPhase t
  let f := tableFrame (t.val%76)
  let u := sixValue rotation t.val
  let v := sixValue rotation tn.val
  obtain ⟨P,T,hA,hP⟩ := split_two (R t) (j+1) (by have hh := hw t; omega)
  rw [h9] at hA
  have hfhi : f.highIn≤1 := (table_shape _ (Nat.mod_lt _ (by decide))).highIn
  have hc0 : sixCarry rotation t.val≤1 := by
    have hs := six_bound rotation t.val
    unfold sixCarry
    omega
  have gh : f.highLeft0.length=0 := by
    simpa [f,hH] using (original_prefix_geometry t).1
  have gm := (original_prefix_geometry t).2
  have edge := h t.val t.isLt
  change Accept (rightFrame f (sixCarry rotation t.val) (sixDigit rotation t.val) v)
    ([u,u]++R t) ([v,v]++R tn) at edge
  rw [hA] at edge
  have hPc : ([u,u]++P).length=j+3 := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  cases hm : Six.moving t with
  | false =>
      have gm0 : f.targetLeft.length=0 := by simpa [f,hm] using gm
      have hn : ([u,u]++P).length=f.targetLeft.length+(j+3) := by omega
      have hz : j+3+1<([v,v]++R tn).length := by
        have hh := hw tn
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have he := physical_low_nine_cells f ([u,u]++P) T ([v,v]++R tn)
        (coeff (R t) (j+2)) (sixCarry rotation t.val) (sixDigit rotation t.val) v (j+3)
        hc0 hfhi gh hn hz (by simpa only [List.append_assoc] using edge)
      simpa only [hm,Bool.false_eq_true,if_false,coeff,List.cons_append,List.nil_append,
        List.drop_succ_cons] using he
  | true =>
      have gm1 : f.targetLeft.length=1 := by simpa [f,hm] using gm
      have hn : ([u,u]++P).length=f.targetLeft.length+(j+2) := by omega
      have hz : j+2+1<([v,v]++R tn).length := by
        have hh := hw tn
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have he := physical_low_nine_cells f ([u,u]++P) T ([v,v]++R tn)
        (coeff (R t) (j+2)) (sixCarry rotation t.val) (sixDigit rotation t.val) v (j+2)
        hc0 hfhi gh hn hz (by simpa only [List.append_assoc] using edge)
      simpa only [hm,if_true,coeff,List.cons_append,List.nil_append,List.drop_succ_cons] using he

#print axioms physical_low_nine_cells
#print axioms right228_low_nine_cells
end N76RightLowNineCells

