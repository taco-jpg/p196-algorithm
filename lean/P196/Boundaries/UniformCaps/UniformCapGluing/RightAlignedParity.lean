import P196.Boundaries.UniformCaps.UniformCapGluing.RightInteriorCoherenceApplication

/-! Adjacent-neighbour carry resets determine the parity of an aligned
output cell. The middle source coefficient is unrestricted. The physical
projection reuses the accepted aligned_coefficients interface; list splitting
and original-frame bindings reuse the credited RightInteriorCoherenceApplication
boilerplate. No zero-output hypothesis or extra return identity is assumed. -/
namespace N76RightAlignedParity
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem non_nine_carry_reset (a c : Nat) (ha : a≤18)
    (hn : a≠9) (hc : c≤1) : (a+c)/10=a/10 := by
  omega

private theorem middle_parity (b l r : Nat) :
    ((b+l)%10+(b+r)%10)%2=(l+r)%2 := by
  omega

private theorem coeff_append_right (A B : List Nat) (k : Nat) :
    coeff (A++B) (A.length+k)=coeff B k := by
  simp only [coeff,List.drop_append,List.drop_eq_nil_of_le (by omega : A.length≤A.length+k),
    Nat.add_sub_cancel_left,List.nil_append]

private theorem coeff_append_left (A B : List Nat) (k : Nat) (hk : k<A.length) :
    coeff (A++B) k=coeff A k := by
  induction A generalizing k with
  | nil => simp at hk
  | cons a A ih =>
      cases k with
      | zero => rfl
      | succ k =>
          have h : k<A.length := by simpa using hk
          simpa only [coeff,List.cons_append,List.drop_succ_cons] using ih k h

/-- Both actual normalizations and all selected pads remain in Accept.
Only the two neighbouring source coefficients must differ from nine. -/
theorem physical_aligned_neighbour_parity
    (f : CapFrame) (P T Z : List Nat) (a b c l d v n : Nat)
    (hl : l≤1) (hh : f.highIn≤1) (hH : f.highLeft0.length=0)
    (hn : P.length+1=f.targetLeft.length+n) (hz : n<Z.length)
    (ha9 : a≠9) (hc9 : c≠9)
    (hcap : Accept (rightFrame f l d v) (P++a::b::c::T) Z) :
    coeff Z n%2=(a/10+c/10)%2 := by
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
  have hla := non_nine_carry_reset a (exitCarry P l) ha ha9 hlP
  have hrc := non_nine_carry_reset c (exitCarry T.reverse f.highIn) hc hc9 hrT
  have hraw : frameWindow (rightFrame f l d v) (P++a::b::c::T) =
      window (P++a::b::c::T) l f.highIn
        (loPad (rightFrame f l d v) (P++a::b::c::T)) []
        (endPad (rightFrame f l d v) (P++a::b::c::T)) := by
    simp [frameWindow,rightFrame,loPad,endPad,hH]
  have he := congrArg (fun W => coeff W (P.length+1)) hcap.2.2.1
  dsimp only at he
  rw [hraw] at he
  have hp := (aligned_coefficients (P++[a]) T
    (loPad (rightFrame f l d v) (P++a::b::c::T))
    (endPad (rightFrame f l d v) (P++a::b::c::T)) b c l f.highIn).1
  have hp' : coeff
      (window (P++a::b::c::T) l f.highIn
        (loPad (rightFrame f l d v) (P++a::b::c::T)) []
        (endPad (rightFrame f l d v) (P++a::b::c::T))) (P.length+1) =
      (b+(a+exitCarry P l)/10)%10+
        (b+(c+exitCarry T.reverse f.highIn)/10)%10 := by
    simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_zero,
      List.cons_append,List.nil_append,List.append_assoc,exit_append,exitCarry,
      List.reverse_cons] using hp
  rw [hp',hla,hrc] at he
  have htarget : coeff
      ((rightFrame f l d v).targetLeft++Z++(rightFrame f l d v).targetRight)
      (P.length+1)=coeff Z n := by
    rw [hn]
    change coeff ((List.replicate f.targetLeft.length v)++Z++f.targetRight)
      (f.targetLeft.length+n)=coeff Z n
    rw [List.append_assoc]
    simpa only [List.length_replicate] using
      ((coeff_append_right (List.replicate f.targetLeft.length v) (Z++f.targetRight) n).trans
        (coeff_append_left Z f.targetRight n hz))
  rw [htarget] at he
  rw [←he]
  exact middle_parity b (a/10) (c/10)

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

/-- All actual low frames, arbitrary scalar rotation and original modulo228
successor. A moving frame uses target j; a stationary frame uses target j+1.
The source neighbours j and j+2 are the same actual row, not independent ports. -/
theorem right228_low_neighbour_parity
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat) (hH : Six.high t=false)
    (hw : ∀ p : Fin 228, j+3≤(R p).length)
    (ha9 : coeff (R t) j≠9) (hc9 : coeff (R t) (j+2)≠9) :
    coeff (R (nextPhase t)) (if Six.moving t then j else j+1)%2 =
      (coeff (R t) j/10+coeff (R t) (j+2)/10)%2 := by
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
      have hz : j+3<([v,v]++R tn).length := by
        have hh := hw tn
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have he := physical_aligned_neighbour_parity f ([u,u]++P) T ([v,v]++R tn)
        (coeff (R t) j) (coeff (R t) (j+1)) (coeff (R t) (j+2))
        (sixCarry rotation t.val) (sixDigit rotation t.val) v (j+3)
        hc0 hfhi gh hn hz ha9 hc9 (by simpa only [List.append_assoc] using edge)
      simpa only [hm,Bool.false_eq_true,if_false,coeff,List.cons_append,List.nil_append,
        List.drop_succ_cons] using he
  | true =>
      have gm1 : f.targetLeft.length=1 := by simpa [f,hm] using gm
      have hn : ([u,u]++P).length+1=f.targetLeft.length+(j+2) := by omega
      have hz : j+2<([v,v]++R tn).length := by
        have hh := hw tn
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have he := physical_aligned_neighbour_parity f ([u,u]++P) T ([v,v]++R tn)
        (coeff (R t) j) (coeff (R t) (j+1)) (coeff (R t) (j+2))
        (sixCarry rotation t.val) (sixDigit rotation t.val) v (j+2)
        hc0 hfhi gh hn hz ha9 hc9 (by simpa only [List.append_assoc] using edge)
      simpa only [hm,if_true,coeff,List.cons_append,List.nil_append,List.drop_succ_cons] using he

#print axioms non_nine_carry_reset
#print axioms physical_aligned_neighbour_parity
#print axioms right228_low_neighbour_parity
end N76RightAlignedParity
