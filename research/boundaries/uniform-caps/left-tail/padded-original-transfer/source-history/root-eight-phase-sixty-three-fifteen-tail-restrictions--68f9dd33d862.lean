import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyThreeFifteenNineFollowing

/-! Two further complete-map restrictions for the SAME phase63 head15
record. The head8 case uses the literal state6/9 deficit and the exact
phase64 length, including the terminal10 boundary. The head11 case uses
both full64 and full66 with the preserved positive following carry.
The actual head13 caller retains the earlier four-row record.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixtyThreeEightFutureRows PhaseSixtyThreeFifteenNineFollowing
open PhaseFiftyThreeSeventeenLateRecurrence
open PhaseSixtyOneThirteenPhaseFiftyNineSixSeven
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixtyThreeFifteenTailRestrictions

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem positive_head_nonempty (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : W≠[] := by
  intro hw
  have hz : (0:Nat)=n := by simpa only [hw,List.headD_nil] using hh
  omega

private theorem appended_head (X Y : List Nat) (hX : X≠[]) :
    (X++Y).headD 0=X.headD 0 := by
  cases X with
  | nil => exact False.elim (hX rfl)
  | cons x X => rfl

private theorem small_quot (x s : Nat) (hx : x≤8) (hs : s≤1) :
    (x+s)/10=0 := by omega

private theorem ten_quot (s : Nat) (hs : s≤1) :
    (10+s)/10=1 := by omega

private theorem eleven_quot (s : Nat) (hs : s≤1) :
    (11+s)/10=1 := by omega

private theorem eighteen_quot (s : Nat) (hs : s≤1) :
    (18+s)/10=1 := by omega

private theorem bit_ne_zero_one (s : Nat) (hs : s≤1) (hn : s≠0) :
    s=1 := by omega

private theorem cancel_length (x y : Nat) (h : x+1=y+1) : x=y := by omega

private theorem positive_length (x : Nat) (h : x+1=0) : False := by omega

private theorem reverse_double_sixteen (V : List Nat) :
    exitCarry (V++[16,16]).reverse 1=exitCarry V.reverse 1 := by
  rw [List.reverse_append,exit_append] <;> rfl

private theorem eleven_image (s : Nat) (hs : s≤1) :
    2+(11+s)%10=3+s ∧ 3+s≤4 := by omega

private theorem three_bit_out (s : Nat) (hs : s≤1) :
    (3+s+1)%10+1=5+s := by omega

private theorem five_bit_range (s : Nat) (hs : s≤1) :
    5≤5+s ∧ 5+s≤6 := by omega

private theorem five_bit_ne_ten (s : Nat) (hs : s≤1) :
    5+s≠10 := by omega

private theorem middle_image_bounds (t w : Nat)
    (ht0 : 5≤t) (ht1 : t≤6) (hw : w≤1) :
    11≤(t+1)%10+(t+w)%10 ∧
    (t+1)%10+(t+w)%10≤14 ∧ (t+1)/10=0 := by omega

private theorem middle_image_carry (g q : Nat)
    (hg0 : 11≤g) (hg1 : g≤14) (hq : q≤1) :
    (g+q)/10=1 ∧ g%10+4≤8 := by omega

private theorem eight_following (b r : Nat) (hb : b=8)
    (h : b=6 ∨ (b=8 ∧ r=1) ∨ (b=9 ∧ r=0)) : r=1 := by
  rcases h with h|h|h <;> omega

private theorem fifteen_zero_row
    (Q : Nat → List Nat) (R A B : List Nat)
    (h : SixtyThreeEightFutureData Q R A B)
    (hr : R.headD 0=15) (hu : exitCarry R.tail.reverse 1=0) :
    A.headD 0=10 ∧ exitCarry A.tail.reverse 1=0 ∧ B.headD 0=6 := by
  rcases h.rows63_65_67 with h1|h2|h3|h4|h5|h6|h7|h8|h9
  · exact False.elim ((by decide : ¬((15:Nat)=10)) (hr.symm.trans h1.1))
  · exact False.elim ((by decide : ¬((15:Nat)=11)) (hr.symm.trans h2.1))
  · exact False.elim ((by decide : ¬((15:Nat)=11)) (hr.symm.trans h3.1))
  · exact False.elim ((by decide : ¬((15:Nat)=12)) (hr.symm.trans h4.1))
  · exact False.elim ((by decide : ¬((15:Nat)=13)) (hr.symm.trans h5.1))
  · exact False.elim ((by decide : ¬((15:Nat)=13)) (hr.symm.trans h6.1))
  · exact h7.2.2
  · exact False.elim ((by decide : ¬((0:Nat)=1)) (hu.symm.trans h8.2.1))
  · exact False.elim ((by decide : ¬((0:Nat)=1)) (hu.symm.trans h9.2.1))

theorem phase63_fifteen_eight_impossible
    (Q : Nat → List Nat) (R A B : List Nat)
    (h : SixtyThreeEightFutureData Q R A B)
    (hRhead : R.headD 0=15)
    (hUhead : R.tail.headD 0=8) : False := by
  obtain ⟨r,U,hRw⟩ := List.exists_cons_of_ne_nil h.nonempty63_tail
  have hr : r=15 := by simpa only [hRw,List.headD_cons] using hRhead
  subst r
  have hU : bounded U := fun x hx => h.bounded63_tail x
    (by rw [hRw]; exact List.mem_cons_of_mem 15 hx)
  have huHead : U.headD 0=8 := by
    simpa only [hRw,List.tail_cons] using hUhead
  have hUne := positive_head_nonempty U 8 (by decide) huHead
  obtain ⟨u,V,hUw⟩ := List.exists_cons_of_ne_nil hUne
  have hu : u=8 := by simpa only [hUw,List.headD_cons] using huHead
  subst u
  have hV : bounded V := fun x hx => hU x
    (by rw [hUw]; exact List.mem_cons_of_mem 8 hx)
  have hv := reverse_bit V 1 hV (by decide)
  have hUr : exitCarry U.reverse 1=0 := by
    rw [hUw,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using small_quot 8 (exitCarry V.reverse 1) (by decide) hv
  have hRtail : exitCarry R.tail.reverse 1=0 := by
    simpa only [hRw,List.tail_cons] using hUr
  have hRow := fifteen_zero_row Q R A B h hRhead hRtail
  have hUstate : Terminal16State (U++[16,16]) 9 :=
    terminal16_normal_step (U++[16,16]) 6 15
      (by simpa only [hRw,List.cons_append] using h.state63_tail)
      (by decide) (by decide)
  have hDeficit : Terminal16State ((9-1)::(V++[16,16])) 9 := by
    simpa only [hUw,List.cons_append] using hUstate
  have hVreverse : exitCarry V.reverse 1=1 :=
    bit_ne_zero_one (exitCarry V.reverse 1) hv
      (fun hz => terminal16_deficit_reverse_zero_impossible
        (V++[16,16]) 9 (by decide) hDeficit
        ((reverse_double_sixteen V).trans hz))
  let J := aligned U 1 1
  let M := aligned V 0 1
  have hImageR : aligned R 0 1=10::J := by
    simp only [hRw,aligned_cons,hUr,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,J]
  have hJ : bounded J := fun x hx => h.bounded63_image x
    (by rw [hImageR]; exact List.mem_cons_of_mem 10 hx)
  have hJword : J=18::M := by
    simp only [J,hUw,aligned_cons,hVreverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,M]
  have hM : bounded M := fun x hx => hJ x
    (by rw [hJword]; exact List.mem_cons_of_mem 18 hx)
  have hm := reverse_bit M 1 hM (by decide)
  have hJreverse : exitCarry J.reverse 1=1 := by
    rw [hJword,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using eighteen_quot (exitCarry M.reverse 1) hm
  obtain ⟨a,T,hAw⟩ := List.exists_cons_of_ne_nil h.later65_69.nonempty65_tail
  have ha : a=10 := by simpa only [hAw,List.headD_cons] using hRow.1
  subst a
  have hT : bounded T := fun x hx => h.later65_69.bounded65_tail x
    (by rw [hAw]; exact List.mem_cons_of_mem 10 hx)
  have hTzero : exitCarry T.reverse 1=0 := by
    simpa only [hAw,List.tail_cons] using hRow.2.1
  have hTail64 : paddedScan J 1 1 1 4=T++[10] := by
    have hh := h.residual64
    rw [hImageR,hAw,List.cons_append,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan J 1 1 ((10+exitCarry J.reverse 1)%10) 4=T++[10] at ht
    simpa only [hJreverse,Nat.reduceAdd,Nat.reduceMod] using ht
  have hLen : J.length=T.length := by
    have hh := congrArg List.length hTail64
    rw [padded_scan_length] at hh
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    exact cancel_length J.length T.length hh
  have hTne : T≠[] := by
    intro hn
    have hh : M.length+1=0 := by
      simpa only [hJword,hn,List.length_cons,List.length_nil] using hLen
    exact positive_length M.length hh
  have hThead : T.headD 0=10 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail64
    rw [hJword,padded_scan_cons] at hh
    simpa only [List.headD_cons,appended_head T [10] hTne,
      Nat.reduceAdd,Nat.reduceMod] using hh.symm
  obtain ⟨t,W,hTw⟩ := List.exists_cons_of_ne_nil hTne
  have ht : t=10 := by simpa only [hTw,List.headD_cons] using hThead
  subst t
  have hW : bounded W := fun x hx => hT x
    (by rw [hTw]; exact List.mem_cons_of_mem 10 hx)
  have hw := reverse_bit W 1 hW (by decide)
  have hTone : exitCarry T.reverse 1=1 := by
    rw [hTw,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using ten_quot (exitCarry W.reverse 1) hw
  exact (by decide : ¬((0:Nat)=1)) (hTzero.symm.trans hTone)

theorem phase63_fifteen_eleven_impossible
    (Q : Nat → List Nat) (R A B : List Nat)
    (h : SixtyThreeEightFutureData Q R A B)
    (hRhead : R.headD 0=15)
    (hUhead : R.tail.headD 0=11) : False := by
  obtain ⟨r,U,hRw⟩ := List.exists_cons_of_ne_nil h.nonempty63_tail
  have hr : r=15 := by simpa only [hRw,List.headD_cons] using hRhead
  subst r
  have hU : bounded U := fun x hx => h.bounded63_tail x
    (by rw [hRw]; exact List.mem_cons_of_mem 15 hx)
  have huHead : U.headD 0=11 := by
    simpa only [hRw,List.tail_cons] using hUhead
  have hUne := positive_head_nonempty U 11 (by decide) huHead
  obtain ⟨u,V,hUw⟩ := List.exists_cons_of_ne_nil hUne
  have hu : u=11 := by simpa only [hUw,List.headD_cons] using huHead
  subst u
  have hV : bounded V := fun x hx => hU x
    (by rw [hUw]; exact List.mem_cons_of_mem 11 hx)
  have hv := reverse_bit V 1 hV (by decide)
  have hUr : exitCarry U.reverse 1=1 := by
    rw [hUw,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using eleven_quot (exitCarry V.reverse 1) hv
  let J := aligned U 1 1
  let M := aligned V 1 1
  have hImageR : aligned R 0 1=11::J := by
    simp only [hRw,aligned_cons,hUr,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,J]
  have hJ : bounded J := fun x hx => h.bounded63_image x
    (by rw [hImageR]; exact List.mem_cons_of_mem 11 hx)
  have hJword : J=(3+exitCarry V.reverse 1)::M := by
    change aligned U 1 1=(3+exitCarry V.reverse 1)::M
    rw [hUw,aligned_cons]
    change (2+(11+exitCarry V.reverse 1)%10)::M=
      (3+exitCarry V.reverse 1)::M
    exact congrArg (fun x : Nat => x::M) (eleven_image (exitCarry V.reverse 1) hv).1
  have hM : bounded M := fun x hx => hJ x
    (by rw [hJword]; exact List.mem_cons_of_mem (3+exitCarry V.reverse 1) hx)
  have hm := reverse_bit M 1 hM (by decide)
  have hJsmall : 3+exitCarry V.reverse 1≤8 :=
    Nat.le_trans (eleven_image (exitCarry V.reverse 1) hv).2 (by decide)
  have hJzero : exitCarry J.reverse 1=0 := by
    rw [hJword,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using
        small_quot (3+exitCarry V.reverse 1) (exitCarry M.reverse 1) hJsmall hm
  have hImageRreverse : exitCarry (aligned R 0 1).reverse 1=1 := by
    simp only [hImageR,List.reverse_cons,exit_append,exitCarry,hJzero,
      Nat.reduceAdd,Nat.reduceDiv]
  have hAhead : A.headD 0=11 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) h.residual64
    rw [hImageRreverse,hImageR,padded_scan_cons] at hh
    simpa only [List.headD_cons,appended_head A [10] h.later65_69.nonempty65_tail,
      Nat.reduceAdd,Nat.reduceMod] using hh.symm
  obtain ⟨a,T,hAw⟩ := List.exists_cons_of_ne_nil h.later65_69.nonempty65_tail
  have ha : a=11 := by simpa only [hAw,List.headD_cons] using hAhead
  subst a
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
    have hBad : 5+exitCarry V.reverse 1=10 := by
      simpa only [hn,List.nil_append,List.headD_cons,
        three_bit_out (exitCarry V.reverse 1) hv] using hh
    exact five_bit_ne_ten (exitCarry V.reverse 1) hv hBad
  have hThead : T.headD 0=5+exitCarry V.reverse 1 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail64
    rw [hJword,padded_scan_cons] at hh
    simpa only [List.headD_cons,appended_head T [10] hTne,
      three_bit_out (exitCarry V.reverse 1) hv] using hh.symm
  obtain ⟨t,W,hTw⟩ := List.exists_cons_of_ne_nil hTne
  have ht : t=5+exitCarry V.reverse 1 := by
    simpa only [hTw,List.headD_cons] using hThead
  have htBounds : 5≤t ∧ t≤6 := by
    simpa only [ht] using five_bit_range (exitCarry V.reverse 1) hv
  have hW : bounded W := fun x hx => hT x
    (by rw [hTw]; exact List.mem_cons_of_mem t hx)
  have hw := reverse_bit W 1 hW (by decide)
  have hTzero : exitCarry T.reverse 1=0 := by
    rw [hTw,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using
        small_quot t (exitCarry W.reverse 1) (Nat.le_trans htBounds.2 (by decide)) hw
  let L := aligned T 1 1
  let N := aligned W 0 1
  let g := (t+1)%10+(t+exitCarry W.reverse 1)%10
  have hG : 11≤g ∧ g≤14 ∧ (t+1)/10=0 :=
    middle_image_bounds t (exitCarry W.reverse 1) htBounds.1 htBounds.2 hw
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
  have hGcarry := middle_image_carry g (exitCarry N.reverse 0) hG.1 hG.2.1 hn
  have hLreverse : exitCarry L.reverse 0=1 := by
    rw [hLword,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using hGcarry.1
  have hImageAzero : exitCarry (aligned A 1 1).reverse 0=0 := by
    simp only [hImageA,List.reverse_cons,exit_append,exitCarry,hLreverse,
      Nat.reduceAdd,Nat.reduceDiv]
  have hBhead : B.headD 0=8 := by
    have hh := congrArg (fun Z : List Nat => Z.headD 0) h.later65_69.residual66
    rw [hImageAzero,hImageA,padded_scan_cons] at hh
    simpa only [List.headD_cons,appended_head B [4] h.later65_69.nonempty67_tail,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hh.symm
  obtain ⟨b,Z,hBw⟩ := List.exists_cons_of_ne_nil h.later65_69.nonempty67_tail
  have hb : b=8 := by simpa only [hBw,List.headD_cons] using hBhead
  subst b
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
  have hTail66 : paddedScan L 0 0 4 2=Z++[4] := by
    have hh := h.later65_69.residual66
    rw [hImageA,hBw,List.cons_append,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    change paddedScan L 0 0 ((3+exitCarry L.reverse 0)%10) 2=Z++[4] at ht
    simpa only [hLreverse,Nat.reduceAdd,Nat.reduceMod] using ht
  have hZhead : Z.headD 0≤8 := by
    have hh := congrArg (fun Y : List Nat => Y.headD 0) hTail66
    rw [hLword,padded_scan_cons] at hh
    have he : g%10+4=Z.headD 0 := by
      simpa only [List.headD_cons,appended_head Z [4] hZne,Nat.add_zero] using hh
    rw [← he]
    exact hGcarry.2
  obtain ⟨z,Y,hZw⟩ := List.exists_cons_of_ne_nil hZne
  have hz : z≤8 := by simpa only [hZw,List.headD_cons] using hZhead
  have hY : bounded Y := fun x hx => hZ x
    (by rw [hZw]; exact List.mem_cons_of_mem z hx)
  have hy := reverse_bit Y 0 hY (by decide)
  have hZzero : exitCarry Z.reverse 0=0 := by
    rw [hZw,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using small_quot z (exitCarry Y.reverse 0) hz hy
  exact (by decide : ¬((0:Nat)=1)) (hZzero.symm.trans hZreverse)

theorem phase61_thirteen_fifteen_tail_restrictions
    (Q : Nat → List Nat) (C D E F K : List Nat)
    (h : SeventeenLateRecurrenceData Q C D E F K 0 1 0) :
    ∃ X R A B, ThirteenPhase59SixSevenData Q C D E F K X R A B ∧
      (R.headD 0=15 →
        R.tail.headD 0≠8 ∧ R.tail.headD 0≠11 ∧
        (R.tail.headD 0=9 → exitCarry R.tail.reverse 1=0)) := by
  obtain ⟨X,R,A,B,hCut,hNine⟩ :=
    phase61_thirteen_fifteen_nine_zero_following Q C D E F K h
  refine ⟨X,R,A,B,hCut,?_⟩
  intro hr
  exact ⟨fun h8 => phase63_fifteen_eight_impossible Q R A B
      hCut.earlier.head13.future hr h8,
    fun h11 => phase63_fifteen_eleven_impossible Q R A B
      hCut.earlier.head13.future hr h11,
    hNine hr⟩

#print axioms phase63_fifteen_eight_impossible
#print axioms phase63_fifteen_eleven_impossible
#print axioms phase61_thirteen_fifteen_tail_restrictions
end PhaseSixtyThreeFifteenTailRestrictions
end UniformCapLeftTailDynamics
