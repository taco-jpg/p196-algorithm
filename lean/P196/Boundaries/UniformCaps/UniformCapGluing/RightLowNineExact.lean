import P196.Boundaries.UniformCaps.UniformCapGluing.RightAlignedParity
import P196.Boundaries.UniformCaps.UniformCapGluing.RightSpatialFifthCoherence

/-! Exact low-frame image of a source nine between two non-nine neighbours.
This composes the accepted non_nine_carry_reset and accepted_aligned_pair
interfaces. Original collar/crop bookkeeping follows RightLowNineCells and
RightAlignedParity. No normalization, carry induction, or clock is reproved. -/
namespace N76RightLowNineExact
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightAlignedParity N76RightSpatialFifthCoherence

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The full accepted physical edge fixes the image of the middle nine.
Both neighbouring coefficients are actual cells of the same source word. -/
theorem physical_low_nine_exact_neighbours
    (f : CapFrame) (P T Z : List Nat) (a c l d v n : Nat)
    (hl : l≤1) (hh : f.highIn≤1) (hH : f.highLeft0.length=0)
    (hn : P.length+1=f.targetLeft.length+n) (hz : n+1<Z.length)
    (ha9 : a≠9) (hc9 : c≠9)
    (hcap : Accept (rightFrame f l d v) (P++a::9::c::T) Z) :
    coeff Z n=18-9*(a/10+c/10) := by
  have ha : a≤18 := hcap.1 a (List.mem_append_right _ (by simp))
  have hc : c≤18 := hcap.1 c (List.mem_append_right _ (by simp))
  have hP : bounded P := fun x hx => hcap.1 x (List.mem_append_left _ hx)
  have hT : bounded T.reverse := by
    intro x hx
    exact hcap.1 x (List.mem_append_right _ (by
      simp only [List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (List.mem_reverse.mp hx)))))
  have hlP := exit_bound P l hl hP
  have hrT := exit_bound T.reverse f.highIn hh hT
  have hleft : exitCarry (P++[a]) l=a/10 := by
    simpa only [exit_append,exitCarry] using
      (non_nine_carry_reset a (exitCarry P l) ha ha9 hlP)
  have hright : exitCarry (c::T).reverse f.highIn=c/10 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using
      (non_nine_carry_reset c (exitCarry T.reverse f.highIn) hc hc9 hrT)
  have hn' : (P++[a]).length=f.targetLeft.length+n := by
    simpa only [List.length_append,List.length_cons,List.length_nil] using hn
  have he := (accepted_aligned_pair f (P++[a]) T Z 9 c l d v f.targetLeft.length n
    hH rfl hn' hz (by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hcap)).1
  rw [hleft,hright] at he
  have ha10 : a/10≤1 := by omega
  have hc10 : c/10≤1 := by omega
  omega

/- Credited private list-splitting boilerplate copied unchanged from
RightAlignedParity source3e5c; it introduces no new mathematical claim. -/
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
    W=W.take j++W.drop j := (List.take_append_drop j W).symm
    _=W.take j++coeff W j::coeff W (j+1)::coeff W (j+2)::T := by rw [hd,h0,h1,h2]

/-- For any actual original low edge, the source middle nine has a unique
image once both actual neighbouring coefficients differ from nine. The target
is j for moving frames and j+1 for stationary frames; modulo228 is unchanged. -/
theorem right228_low_nine_exact_neighbours
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat) (hH : Six.high t=false)
    (hw : ∀ p : Fin 228, j+3≤(R p).length)
    (h9 : coeff (R t) (j+1)=9)
    (ha9 : coeff (R t) j≠9) (hc9 : coeff (R t) (j+2)≠9) :
    coeff (R (nextPhase t)) (if Six.moving t then j else j+1) =
      18-9*(coeff (R t) j/10+coeff (R t) (j+2)/10) := by
  let tn := nextPhase t
  let f := tableFrame (t.val%76)
  let u := sixValue rotation t.val
  let v := sixValue rotation tn.val
  obtain ⟨P,T,hA,hP⟩ := split_three (R t) j (hw t)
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
  have hPc : ([u,u]++P).length=j+2 := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  cases hm : Six.moving t with
  | false =>
      have gm0 : f.targetLeft.length=0 := by simpa [f,hm] using gm
      have hn : ([u,u]++P).length+1=f.targetLeft.length+(j+3) := by omega
      have hz : j+3+1<([v,v]++R tn).length := by
        have hh := hw tn
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have he := physical_low_nine_exact_neighbours f ([u,u]++P) T ([v,v]++R tn)
        (coeff (R t) j) (coeff (R t) (j+2))
        (sixCarry rotation t.val) (sixDigit rotation t.val) v (j+3)
        hc0 hfhi gh hn hz ha9 hc9 (by simpa only [List.append_assoc] using edge)
      simpa only [hm,Bool.false_eq_true,if_false,coeff,List.cons_append,List.nil_append,
        List.drop_succ_cons] using he
  | true =>
      have gm1 : f.targetLeft.length=1 := by simpa [f,hm] using gm
      have hn : ([u,u]++P).length+1=f.targetLeft.length+(j+2) := by omega
      have hz : j+2+1<([v,v]++R tn).length := by
        have hh := hw tn
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have he := physical_low_nine_exact_neighbours f ([u,u]++P) T ([v,v]++R tn)
        (coeff (R t) j) (coeff (R t) (j+2))
        (sixCarry rotation t.val) (sixDigit rotation t.val) v (j+2)
        hc0 hfhi gh hn hz ha9 hc9 (by simpa only [List.append_assoc] using edge)
      simpa only [hm,if_true,coeff,List.cons_append,List.nil_append,List.drop_succ_cons] using he

#print axioms physical_low_nine_exact_neighbours
#print axioms right228_low_nine_exact_neighbours
end N76RightLowNineExact
