import P196.Boundaries.UniformCaps.UniformCapGluing.RightAlignedParity
import P196.Boundaries.UniformCaps.UniformCapGluing.RightSpatialFifthCoherence

/-! A single actual left neighbour bounds the image of a low-frame nine.
This composes non_nine_carry_reset and the second accepted_aligned_pair
projection. The right carry retains its accepted bound; no explicit right
source neighbour is required. The physical adapter preserves the full crop. -/
namespace N76RightLowNineOneSided
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightAlignedParity N76RightSpatialFifthCoherence

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- A non-nine left neighbour restricts the middle-nine image.
The remaining right tail may be empty and may begin with nine. -/
theorem physical_low_nine_left_neighbour
    (f : CapFrame) (P T Z : List Nat) (a l d v n : Nat)
    (hl : l≤1) (hh : f.highIn≤1) (hH : f.highLeft0.length=0)
    (hn : P.length=f.targetLeft.length+n) (hz : n+1<Z.length)
    (ha9 : a≠9)
    (hcap : Accept (rightFrame f l d v) (P++a::9::T) Z) :
    coeff Z (n+1)+9*(a/10)=9 ∨ coeff Z (n+1)+9*(a/10)=18 := by
  have ha : a≤18 := hcap.1 a (List.mem_append_right _ (by simp))
  have hP : bounded P := fun x hx => hcap.1 x (List.mem_append_left _ hx)
  have hT : bounded T.reverse := by
    intro x hx
    exact hcap.1 x (List.mem_append_right _
      (List.mem_cons_of_mem a (List.mem_cons_of_mem 9 (List.mem_reverse.mp hx))))
  have hlP := exit_bound P l hl hP
  have hrT := exit_bound T.reverse f.highIn hh hT
  have hleft := non_nine_carry_reset a (exitCarry P l) ha ha9 hlP
  have he := (accepted_aligned_pair f P T Z a 9 l d v f.targetLeft.length n
    hH rfl hn hz hcap).2
  rw [hleft] at he
  have ha10 : a/10≤1 := by omega
  omega

/- The list decomposition specializes the accepted RightAlignedParity
split_three boilerplate to two cells; it is not a new carry argument. -/
private theorem split_two (W : List Nat) (j : Nat) (hw : j+2≤W.length) :
    ∃ P T, W=P++coeff W j::coeff W (j+1)::T ∧ P.length=j := by
  have hl : 2≤(W.drop j).length := by simp only [List.length_drop]; omega
  obtain ⟨a,A,ha⟩ := List.exists_cons_of_length_pos (by omega : 0<(W.drop j).length)
  have hlA : 1≤A.length := by rw [ha,List.length_cons] at hl; omega
  obtain ⟨b,T,hb⟩ := List.exists_cons_of_length_pos (by omega : 0<A.length)
  have hd : W.drop j=a::b::T := by rw [ha,hb]
  have h0 : coeff W j=a := by simp only [coeff,hd,List.headD_cons]
  have h1 : coeff W (j+1)=b := by
    simp only [coeff,List.drop_add_one_eq_tail_drop,hd,List.tail_cons,List.headD_cons]
  refine ⟨W.take j,T,?_,List.length_take_of_le (by omega)⟩
  calc
    W=W.take j++W.drop j := (List.take_append_drop j W).symm
    _=W.take j++coeff W j::coeff W (j+1)::T := by rw [hd,h0,h1]

/-- Every original low edge obeys the one-neighbour image restriction.
The target is j for moving frames and j+1 for stationary frames. Only two
free source cells are required; arbitrary rotation and modulo228 closure
are retained. -/
theorem right228_low_nine_left_neighbour
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat) (hH : Six.high t=false)
    (hw : ∀ p : Fin 228, j+2≤(R p).length)
    (h9 : coeff (R t) (j+1)=9)
    (ha9 : coeff (R t) j≠9) :
    coeff (R (nextPhase t)) (if Six.moving t then j else j+1)+
        9*(coeff (R t) j/10)=9 ∨
      coeff (R (nextPhase t)) (if Six.moving t then j else j+1)+
        9*(coeff (R t) j/10)=18 := by
  let tn := nextPhase t
  let f := tableFrame (t.val%76)
  let u := sixValue rotation t.val
  let v := sixValue rotation tn.val
  obtain ⟨P,T,hA,hP⟩ := split_two (R t) j (hw t)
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
      have hn : ([u,u]++P).length=f.targetLeft.length+(j+2) := by omega
      have hz : j+2+1<([v,v]++R tn).length := by
        have hh := hw tn
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have he := physical_low_nine_left_neighbour f ([u,u]++P) T ([v,v]++R tn)
        (coeff (R t) j) (sixCarry rotation t.val) (sixDigit rotation t.val) v (j+2)
        hc0 hfhi gh hn hz ha9 (by simpa only [List.append_assoc] using edge)
      simpa only [hm,Bool.false_eq_true,if_false,coeff,List.cons_append,List.nil_append,
        List.drop_succ_cons] using he
  | true =>
      have gm1 : f.targetLeft.length=1 := by simpa [f,hm] using gm
      have hn : ([u,u]++P).length=f.targetLeft.length+(j+1) := by omega
      have hz : j+1+1<([v,v]++R tn).length := by
        have hh := hw tn
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have he := physical_low_nine_left_neighbour f ([u,u]++P) T ([v,v]++R tn)
        (coeff (R t) j) (sixCarry rotation t.val) (sixDigit rotation t.val) v (j+1)
        hc0 hfhi gh hn hz ha9 (by simpa only [List.append_assoc] using edge)
      simpa only [hm,if_true,coeff,List.cons_append,List.nil_append,List.drop_succ_cons] using he

#print axioms physical_low_nine_left_neighbour
#print axioms right228_low_nine_left_neighbour
end N76RightLowNineOneSided
