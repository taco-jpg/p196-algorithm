import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyNineSeventyFiveCollar

/-! The SAME complete69/70 maps exclude the remaining16,9 prefix.
The phase71 target tail is retained, including its literal final10.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixtyNineSeventyFiveCollar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyNineSixteenNine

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

private theorem sixteen_row (x r y : Nat) (hx : x=16)
    (h : (x=11 ∧ r=1 ∧ y=10) ∨ (x=12 ∧ r=1 ∧ y=12) ∨
      (x=16 ∧ r=0 ∧ y=10) ∨ (x=17 ∧ r=0 ∧ y=12)) :
    r=0 ∧ y=10 := by
  rcases h with h|h|h|h <;> omega

private theorem ten_row (x r y : Nat) (hx : x=10)
    (h : (x=10 ∧ r=1 ∧ y=10) ∨ (x=15 ∧ r=0 ∧ y=10) ∨
      (x=12 ∧ r=1 ∧ y=14) ∨ (x=17 ∧ r=0 ∧ y=14)) :
    r=1 := by
  rcases h with h|h|h|h <;> omega

private theorem nine_zero (s : Nat) (hs : s≤1)
    (h : (9+s)/10=0) : s=0 := by omega

private theorem thirteen_carry (s : Nat) (hs : s≤1) :
    (13+s)/10=1 ∧ (13+s)%10=3+s := by omega

private theorem small_zero (x s : Nat) (hx : x≤4) (hs : s≤1) :
    (x+s)/10=0 := by omega

private theorem three_bit_ne_ten (s : Nat) (hs : s≤1) :
    3+s≠10 := by omega

theorem phase69_sixteen_nine_impossible
    (Q : Nat → List Nat) (h : SixtyNineStateSevenData Q)
    (hHead : (Q 69).headD 0=16)
    (hNext : (Q 69).tail.headD 0=9) : False := by
  have hRow69 := sixteen_row ((Q 69).headD 0)
    (exitCarry (Q 69).tail.reverse 1) ((Q 71).headD 0) hHead h.rows69
  obtain ⟨U,h69⟩ := head_word (Q 69) 16 (by decide) hHead
  have hU : bounded U := fun x hx => h.following.bounded69 x
    (by rw [h69]; exact List.mem_cons_of_mem 16 hx)
  have hUhead : U.headD 0=9 := by
    simpa only [h69,List.tail_cons] using hNext
  obtain ⟨Y,hUw⟩ := head_word U 9 (by decide) hUhead
  have hY : bounded Y := fun x hx => hU x
    (by rw [hUw]; exact List.mem_cons_of_mem 9 hx)
  have hy := reverse_bit Y 1 hY (by decide)
  have hUr : exitCarry U.reverse 1=0 := by
    simpa only [h69,List.tail_cons] using hRow69.1
  have hYzero : exitCarry Y.reverse 1=0 := by
    have hz : (9+exitCarry Y.reverse 1)/10=0 := by
      simpa only [hUw,List.reverse_cons,exit_append,exitCarry] using hUr
    exact nine_zero _ hy hz
  let M := aligned Y 1 1
  have h70 : Q 70=13::9::M := by
    calc
      Q 70=aligned (16::U) 1 1 := by rw [h.following.full69,h69]
      _=13::aligned U 1 1 := by
        simp only [aligned_cons,hUr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      _=13::9::M := by
        simp only [hUw,aligned_cons,hYzero,Nat.reduceAdd,Nat.reduceMod,
          Nat.reduceDiv,M]
  have h9M : bounded (9::M) := fun x hx => h.following.bounded70 x
    (by rw [h70]; exact List.mem_cons_of_mem 13 hx)
  have h9Mr := reverse_bit (9::M) 1 h9M (by decide)
  have h70r : exitCarry (Q 70).reverse 1=1 := by
    rw [h70,List.reverse_cons,exit_append]
    change (13+exitCarry (9::M).reverse 1)/10=1
    exact (thirteen_carry _ h9Mr).1
  obtain ⟨T,h71⟩ := head_word (Q 71) 10 (by decide) hRow69.2
  have hT : bounded T := fun x hx => h.following.bounded71 x
    (by rw [h71]; exact List.mem_cons_of_mem 10 hx)
  have hTr : exitCarry T.reverse 1=1 := by
    have hh := ten_row ((Q 71).headD 0) (exitCarry (Q 71).tail.reverse 1)
      ((Q 73).headD 0) hRow69.2 h.rows71
    simpa only [h71,List.tail_cons] using hh
  have hTail70 : paddedScan (9::M) 1 1
      ((13+exitCarry (9::M).reverse 1)%10) 4=T++[10] := by
    have hh := h.following.full70
    rw [h70r,h70,h71,List.cons_append,padded_scan_cons] at hh
    exact (List.cons.inj hh).2
  have hOut : (T++[10]).headD 0=3+exitCarry (9::M).reverse 1 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail70
    rw [padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add,
      (thirteen_carry _ h9Mr).2] using hh.symm
  have hTne : T≠[] := by
    intro hz
    have he : (10:Nat)=3+exitCarry (9::M).reverse 1 := by
      simpa only [hz,List.nil_append,List.headD_cons] using hOut
    exact three_bit_ne_ten _ h9Mr he.symm
  have hThead : T.headD 0≤4 := by
    have he : T.headD 0=3+exitCarry (9::M).reverse 1 := by
      simpa only [appended_head T [10] hTne] using hOut
    omega
  obtain ⟨t,W,hTw⟩ := List.exists_cons_of_ne_nil hTne
  have ht : t≤4 := by simpa only [hTw,List.headD_cons] using hThead
  have hW : bounded W := fun x hx => hT x
    (by rw [hTw]; exact List.mem_cons_of_mem t hx)
  have hw := reverse_bit W 1 hW (by decide)
  have hTzero : exitCarry T.reverse 1=0 := by
    rw [hTw,List.reverse_cons,exit_append]
    change (t+exitCarry W.reverse 1)/10=0
    exact small_zero _ _ ht hw
  exact (by decide : ¬((0:Nat)=1)) (hTzero.symm.trans hTr)

#print axioms phase69_sixteen_nine_impossible
end PhaseSixtyNineSixteenNine
end UniformCapLeftTailDynamics
