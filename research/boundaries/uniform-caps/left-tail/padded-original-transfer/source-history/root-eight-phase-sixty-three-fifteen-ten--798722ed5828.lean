import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyThreeEightFutureRows
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyNineSixteenNine

/-! The SAME phase63 tail cannot start15,10.
Full64,66,68 retain every output tail and force the forbidden16,9
phase69 prefix. The original future record supplies the full70 contact.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixtyThreeEightFutureRows PhaseSixtyNineSeventyFiveCollar
open PhaseSixtyNineSixteenNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyThreeFifteenTen

private theorem head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : ∃ U, W=n::U := by
  have hne : W≠[] := by
    intro hz
    have he : (0:Nat)=n := by simpa only [hz,List.headD_nil] using hh
    omega
  obtain ⟨w,U,hw⟩ := List.exists_cons_of_ne_nil hne
  have he : w=n := by simpa only [hw,List.headD_cons] using hh
  exact ⟨U,by simpa only [he] using hw⟩

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem appended_head (X Y : List Nat) (hX : X≠[]) :
    (X++Y).headD 0=X.headD 0 := by
  cases X with
  | nil => exact False.elim (hX rfl)
  | cons x X => rfl

private theorem small_quot (x s : Nat) (hx : x≤8) (hs : s≤1) :
    (x+s)/10=0 := by omega

private theorem ten_quot (s : Nat) (hs : s≤1) :
    (10+s)/10=1 := by omega

private theorem ten_image (s : Nat) (hs : s≤1) :
    1+(10+s)%10=1+s ∧ 1+s≤2 := by omega

private theorem one_bit_out (s : Nat) (hs : s≤1) :
    (1+s+1)%10+1=3+s := by omega

private theorem three_bit_range (s : Nat) (hs : s≤1) :
    3≤3+s ∧ 3+s≤4 ∧ 3+s≠10 := by omega

private theorem middle_image_bounds (t w : Nat)
    (ht0 : 3≤t) (ht1 : t≤4) (hw : w≤1) :
    7≤(t+1)%10+(t+w)%10 ∧
    (t+1)%10+(t+w)%10≤10 ∧ (t+1)/10=0 := by omega

private theorem three_bit_mod (s : Nat) (hs : s≤1) :
    (3+s)%10=3+s := by omega

private theorem positive_reverse_lower (z s : Nat) (hs : s≤1)
    (h : (z+s)/10=1) : 9≤z := by omega

private theorem middle_following_range (g q z : Nat)
    (hg0 : 7≤g) (hg1 : g≤10) (hq : q≤1)
    (hz : 9≤z) (he : g%10+3+(g+q)/10=z) :
    10≤z ∧ z≤13 := by omega

private theorem following_image_range (z s : Nat)
    (hz0 : 10≤z) (hz1 : z≤13) (hs : s≤1) :
    z%10+(z+s)%10≤7 ∧ z/10=1 := by omega

private theorem eighteen_quot (s : Nat) (hs : s≤1) :
    (18+s)/10=1 := by omega

private theorem following_output (g : Nat) (hg : g≤7) :
    (g+1)%10+8=9+g := by omega

private theorem sixteen_row (x r y : Nat) (hx : x=16)
    (h : (x=11 ∧ r=1 ∧ y=10) ∨ (x=12 ∧ r=1 ∧ y=12) ∨
      (x=16 ∧ r=0 ∧ y=10) ∨ (x=17 ∧ r=0 ∧ y=12)) :
    r=0 := by
  rcases h with h|h|h|h <;> omega

private theorem eight_following (b r : Nat) (hb : b=8)
    (h : b=6 ∨ (b=8 ∧ r=1) ∨ (b=9 ∧ r=0)) : r=1 := by
  rcases h with h|h|h <;> omega

private theorem nine_zero_offset (g q : Nat)
    (h : (9+g+q)/10=0) : g=0 := by omega

theorem phase63_fifteen_ten_impossible
    (Q : Nat → List Nat) (R A B : List Nat)
    (h : SixtyThreeEightFutureData Q R A B)
    (hRhead : R.headD 0=15)
    (hUhead : R.tail.headD 0=10) : False := by
  obtain ⟨U,hRw⟩ := head_word R 15 (by decide) hRhead
  have hU : bounded U := fun x hx => h.bounded63_tail x
    (by rw [hRw]; exact List.mem_cons_of_mem 15 hx)
  have huHead : U.headD 0=10 := by
    simpa only [hRw,List.tail_cons] using hUhead
  obtain ⟨V,hUw⟩ := head_word U 10 (by decide) huHead
  have hV : bounded V := fun x hx => hU x
    (by rw [hUw]; exact List.mem_cons_of_mem 10 hx)
  have hv := reverse_bit V 1 hV (by decide)
  have hUr : exitCarry U.reverse 1=1 := by
    rw [hUw,List.reverse_cons,exit_append]
    change (10+exitCarry V.reverse 1)/10=1
    exact ten_quot _ hv
  let J := aligned U 1 1
  let M := aligned V 1 1
  have hImageR : aligned R 0 1=11::J := by
    simp only [hRw,aligned_cons,hUr,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,J]
  have hJ : bounded J := fun x hx => h.bounded63_image x
    (by rw [hImageR]; exact List.mem_cons_of_mem 11 hx)
  have hJword : J=(1+exitCarry V.reverse 1)::M := by
    change aligned U 1 1=(1+exitCarry V.reverse 1)::M
    rw [hUw,aligned_cons]
    change (1+(10+exitCarry V.reverse 1)%10)::M=
      (1+exitCarry V.reverse 1)::M
    exact congrArg (fun x : Nat => x::M) (ten_image _ hv).1
  have hM : bounded M := fun x hx => hJ x
    (by rw [hJword]; exact List.mem_cons_of_mem (1+exitCarry V.reverse 1) hx)
  have hm := reverse_bit M 1 hM (by decide)
  have hJzero : exitCarry J.reverse 1=0 := by
    rw [hJword,List.reverse_cons,exit_append]
    change (1+exitCarry V.reverse 1+exitCarry M.reverse 1)/10=0
    exact small_quot _ _ (Nat.le_trans (ten_image _ hv).2 (by decide)) hm
  have hImageRreverse : exitCarry (aligned R 0 1).reverse 1=1 := by
    simp only [hImageR,List.reverse_cons,exit_append,exitCarry,hJzero,
      Nat.reduceAdd,Nat.reduceDiv]
  have hAhead : A.headD 0=11 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h.residual64
    rw [hImageRreverse,hImageR,padded_scan_cons] at hh
    simpa only [List.headD_cons,appended_head A [10] h.later65_69.nonempty65_tail,
      Nat.reduceAdd,Nat.reduceMod] using hh.symm
  obtain ⟨T,hAw⟩ := head_word A 11 (by decide) hAhead
  have hT : bounded T := fun x hx => h.later65_69.bounded65_tail x
    (by rw [hAw]; exact List.mem_cons_of_mem 11 hx)
  have hTail64 : paddedScan J 1 1 1 4=T++[10] := by
    have hh := h.residual64
    rw [hImageR,hAw,List.cons_append,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan J 1 1 ((11+exitCarry J.reverse 1)%10) 4=T++[10] at ht
    simpa only [hJzero,Nat.reduceAdd,Nat.reduceMod] using ht
  have hTne : T≠[] := by
    intro hn
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail64
    rw [hJword,padded_scan_cons] at hh
    have hBad : 3+exitCarry V.reverse 1=10 := by
      simpa only [hn,List.nil_append,List.headD_cons,
        one_bit_out (exitCarry V.reverse 1) hv] using hh
    exact (three_bit_range _ hv).2.2 hBad
  have hThead : T.headD 0=3+exitCarry V.reverse 1 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail64
    rw [hJword,padded_scan_cons] at hh
    simpa only [List.headD_cons,appended_head T [10] hTne,
      one_bit_out (exitCarry V.reverse 1) hv] using hh.symm
  obtain ⟨t,W,hTw⟩ := List.exists_cons_of_ne_nil hTne
  have ht : t=3+exitCarry V.reverse 1 := by
    simpa only [hTw,List.headD_cons] using hThead
  have htBounds : 3≤t ∧ t≤4 := by
    rw [ht]
    exact ⟨(three_bit_range _ hv).1,(three_bit_range _ hv).2.1⟩
  have hW : bounded W := fun x hx => hT x
    (by rw [hTw]; exact List.mem_cons_of_mem t hx)
  have hw := reverse_bit W 1 hW (by decide)
  have hTzero : exitCarry T.reverse 1=0 := by
    rw [hTw,List.reverse_cons,exit_append]
    change (t+exitCarry W.reverse 1)/10=0
    exact small_quot _ _ (Nat.le_trans htBounds.2 (by decide)) hw
  let L := aligned T 1 1
  let N := aligned W 0 1
  let g := (t+1)%10+(t+exitCarry W.reverse 1)%10
  have hG : 7≤g ∧ g≤10 ∧ (t+1)/10=0 :=
    middle_image_bounds _ _ htBounds.1 htBounds.2 hw
  have hImageA : aligned A 1 1=3::L := by
    simp only [hAw,aligned_cons,hTzero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,L]
  have hL : bounded L := fun x hx => h.later65_69.bounded65_image x
    (by rw [hImageA]; exact List.mem_cons_of_mem 3 hx)
  have hLword : L=g::N := by
    simp only [L,hTw,aligned_cons,hG.2.2,g,N]
  have hN : bounded N := fun x hx => hL x
    (by rw [hLword]; exact List.mem_cons_of_mem g hx)
  have hn := reverse_bit N 0 hN (by decide)
  have hl := reverse_bit L 0 hL (by decide)
  have hLreverse : exitCarry L.reverse 0=(g+exitCarry N.reverse 0)/10 := by
    simpa only [hLword,List.reverse_cons,exit_append,exitCarry]
  have hImageAzero : exitCarry (aligned A 1 1).reverse 0=0 := by
    rw [hImageA,List.reverse_cons,exit_append]
    change (3+exitCarry L.reverse 0)/10=0
    exact small_quot _ _ (by decide) hl
  have hBhead : B.headD 0=8 := by
    have hh := congrArg (fun Z : List Nat => Z.headD 0) h.later65_69.residual66
    rw [hImageAzero,hImageA,padded_scan_cons] at hh
    simpa only [List.headD_cons,appended_head B [4] h.later65_69.nonempty67_tail,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hh.symm
  obtain ⟨Z,hBw⟩ := head_word B 8 (by decide) hBhead
  have hZ : bounded Z := fun x hx => h.later65_69.bounded67_tail x
    (by rw [hBw]; exact List.mem_cons_of_mem 8 hx)
  have hZreverse : exitCarry Z.reverse 0=1 := by
    have hz := eight_following (B.headD 0) (exitCarry B.tail.reverse 0)
      hBhead h.following65_75.tail67_rows
    simpa only [hBw,List.tail_cons] using hz
  have hZne : Z≠[] := by
    intro hz
    have hBad : (0:Nat)=1 := by
      simpa only [hz,List.reverse_nil,exitCarry] using hZreverse
    exact (by decide : ¬((0:Nat)=1)) hBad
  obtain ⟨z,Y,hZw⟩ := List.exists_cons_of_ne_nil hZne
  have hY : bounded Y := fun x hx => hZ x
    (by rw [hZw]; exact List.mem_cons_of_mem z hx)
  have hy := reverse_bit Y 0 hY (by decide)
  have hzLower : 9≤z := by
    have he : (z+exitCarry Y.reverse 0)/10=1 := by
      simpa only [hZw,List.reverse_cons,exit_append,exitCarry] using hZreverse
    exact positive_reverse_lower _ _ hy he
  have hTail66 : paddedScan L 0 0 (3+exitCarry L.reverse 0) 2=Z++[4] := by
    have hh := h.later65_69.residual66
    rw [hImageA,hBw,List.cons_append,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan L 0 0 ((3+exitCarry L.reverse 0)%10) 2=Z++[4] at ht
    simpa only [three_bit_mod _ hl] using ht
  have hZoutput : g%10+3+(g+exitCarry N.reverse 0)/10=z := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hTail66
    rw [hLreverse,hLword,padded_scan_cons,hZw] at hh
    simpa only [List.cons_append,List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
  have hzRange : 10≤z ∧ z≤13 :=
    middle_following_range _ _ _ hG.1 hG.2.1 hn hzLower hZoutput
  let K := aligned Z 0 0
  let P := aligned Y 1 0
  let k := z%10+(z+exitCarry Y.reverse 0)%10
  have hk : k≤7 ∧ z/10=1 :=
    following_image_range _ _ hzRange.1 hzRange.2 hy
  have hImageB : aligned B 1 0=18::K := by
    simp only [hBw,aligned_cons,hZreverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,K]
  have hK : bounded K := fun x hx => h.later65_69.bounded67_image x
    (by rw [hImageB]; exact List.mem_cons_of_mem 18 hx)
  have hKword : K=k::P := by
    simp only [K,hZw,aligned_cons,Nat.add_zero,hk.2,k,P]
  have hP : bounded P := fun x hx => hK x
    (by rw [hKword]; exact List.mem_cons_of_mem k hx)
  have hp := reverse_bit P 0 hP (by decide)
  have hKzero : exitCarry K.reverse 0=0 := by
    rw [hKword,List.reverse_cons,exit_append]
    change (k+exitCarry P.reverse 0)/10=0
    exact small_quot _ _ (Nat.le_trans hk.1 (by decide)) hp
  have hImageBone : exitCarry (aligned B 1 0).reverse 0=1 := by
    simp only [hImageB,List.reverse_cons,exit_append,exitCarry,hKzero,
      Nat.reduceAdd,Nat.reduceDiv]
  have h69head : (Q 69).headD 0=16 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) h.later65_69.residual68
    rw [hImageBone,hImageB,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.reduceAdd,Nat.reduceMod] using hh.symm
  obtain ⟨O,h69w⟩ := head_word (Q 69) 16 (by decide) h69head
  have hO : bounded O := fun x hx => h.following65_75.following.following.bounded69 x
    (by rw [h69w]; exact List.mem_cons_of_mem 16 hx)
  have hOr : exitCarry O.reverse 1=0 := by
    have hr := sixteen_row ((Q 69).headD 0) (exitCarry (Q 69).tail.reverse 1)
      ((Q 71).headD 0) h69head h.following65_75.following.rows69
    simpa only [h69w,List.tail_cons] using hr
  have hTail68 : paddedScan K 1 0 8 8=O := by
    have hh := h.later65_69.residual68
    rw [hImageB,h69w,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan K 1 0 ((18+exitCarry K.reverse 0)%10) 8=O at ht
    simpa only [hKzero,Nat.reduceAdd,Nat.reduceMod] using ht
  have hOhead : O.headD 0=9+k := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hTail68
    rw [hKword,padded_scan_cons] at hh
    simpa only [List.headD_cons,following_output k hk.1] using hh.symm
  obtain ⟨Otail,hOw⟩ := head_word O (9+k) (by omega) hOhead
  have hkZero : k=0 := by
    have he : (9+k+exitCarry Otail.reverse 1)/10=0 := by
      simpa only [hOw,List.reverse_cons,exit_append,exitCarry] using hOr
    exact nine_zero_offset _ _ he
  have h69next : (Q 69).tail.headD 0=9 := by
    simpa only [h69w,List.tail_cons,hkZero,Nat.add_zero] using hOhead
  exact phase69_sixteen_nine_impossible Q h.following65_75.following h69head h69next

theorem returning_phase63_fifteen_ten_impossible
    (Q : Nat → List Nat) (R : List Nat)
    (hReturn : ReturningLeftCap 0 Q) (h63 : Q 63=8::R)
    (hRhead : R.headD 0=15) (hUhead : R.tail.headD 0=10) : False := by
  obtain ⟨A,B,h⟩ := phase63_eight_future_rows Q R hReturn h63
  exact phase63_fifteen_ten_impossible Q R A B h hRhead hUhead

#print axioms phase63_fifteen_ten_impossible
#print axioms returning_phase63_fifteen_ten_impossible
end PhaseSixtyThreeFifteenTen
end UniformCapLeftTailDynamics
