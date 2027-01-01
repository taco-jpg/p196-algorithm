import P196.UniformCapLeftTailDynamics.RootEightPaddedFifteenTwoThirteenRestriction
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLastFifteenOneExclusion

/-! The SAME last15 right history excludes reflected following cell2.
Complete54/56/58 force the next coefficient13, whereas the retained
zero-padding phase52 map bounds that same coefficient by12.
The full preceding one-excluded record remains in the final result.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates PhaseTwentyTwentyFourSixTenSourcePeeling
open PaddedFifteenTwoThirteenRestriction
open PhaseFiftyThreeSeventeenExcessRightAncestry
open PhaseFiftyThreeSeventeenLastFifteenOneExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenLastFifteenTwoExclusion

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem tail_bounded (W : List Nat) (hW : bounded W) : bounded W.tail := by
  cases W with
  | nil => intro x hx; cases hx
  | cons x X =>
    intro y hy
    exact hW y (List.mem_cons_of_mem x hy)

private theorem head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil => simp only [List.headD_nil] at hh; omega
  | cons x X =>
    simp only [List.headD_cons] at hh
    simpa only [List.tail_cons,hh]

private theorem two_aligned_head (b : Nat) (hb : b≤1) :
    (2+1)%10+(2+b)%10=5+b := by
  have hc : b=0 ∨ b=1 := by omega
  rcases hc with rfl|rfl <;> decide

private theorem five_arithmetic (b q : Nat) (hb : b≤1) (hq : q≤1) :
    (5+b+q)/10=0 ∧ (5+b+q)%10=5+b+q ∧
      (5+b+1)/10=0 ∧ (5+b+1)%10=6+b := by
  have hbc : b=0 ∨ b=1 := by omega
  have hqc : q=0 ∨ q=1 := by omega
  rcases hbc with rfl|rfl <;> rcases hqc with rfl|rfl <;> decide

private theorem seven_aligned_head (b s : Nat) (hb : b≤1) (hs : s≤1) :
    (7+b)%10+(7+b+s)%10=14+2*b+s ∧ (7+b)/10=0 := by
  have hbc : b=0 ∨ b=1 := by omega
  have hsc : s=0 ∨ s=1 := by omega
  rcases hbc with rfl|rfl <;> rcases hsc with rfl|rfl <;> decide

private theorem fourteen_arithmetic (b s k : Nat)
    (hb : b≤1) (hs : s≤1) (hk : k≤1) :
    (14+2*b+s+k)/10=1 ∧
      (14+2*b+s+k)%10=4+2*b+s+k := by
  have hbc : b=0 ∨ b=1 := by omega
  have hsc : s=0 ∨ s=1 := by omega
  have hkc : k=0 ∨ k=1 := by omega
  rcases hbc with rfl|rfl <;> rcases hsc with rfl|rfl <;>
    rcases hkc with rfl|rfl <;> decide

private theorem following_sixteen (b s n r : Nat)
    (hb : b≤1) (hs : s≤1) (hn : n=13+2*b+s)
    (hRows : (n=12 ∧ r=0) ∨ (n=16 ∧ r=1)) :
    b=1 ∧ s=1 ∧ n=16 ∧ r=1 := by
  rcases hRows with h12|h16 <;> omega

private theorem fourteen_mod (q : Nat) (hq : q≤1) :
    (14+q)%10=4+q := by
  have hc : q=0 ∨ q=1 := by omega
  rcases hc with rfl|rfl <;> decide

private theorem small_tail_head (G : List Nat) (i q : Nat)
    (hi : i≤1) (hq : q≤1) :
    (paddedScan G i 0 (2+q) 7).headD 0≤12 := by
  cases G with
  | nil =>
    change 7+i+(2+q)≤12
    omega
  | cons g G =>
    rw [padded_scan_cons]
    simp only [List.headD_cons]
    have hm : (g+i)%10<10 := Nat.mod_lt _ (by decide)
    omega

private theorem zero_padding_two_tail_upper (G V : List Nat)
    (hG : bounded G) (hMap : paddedScan G 0 0 0 7=V)
    (hHead : V.headD 0=2) : V.tail.headD 0≤12 := by
  cases G with
  | nil =>
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    have hBad : (7:Nat)=2 := by
      simpa only [paddedScan,List.headD_cons,hHead] using hh
    exact False.elim ((by decide : ¬((7:Nat)=2)) hBad)
  | cons g G =>
    have hg : g≤18 := hG g (List.mem_cons_self ..)
    have hTail : bounded G := fun y hy => hG y (List.mem_cons_of_mem g hy)
    have hq := reverse_bit G 0 hTail (by decide)
    have hm : g%10=2 := by
      have hh := congrArg (fun L : List Nat => L.headD 0) hMap
      simpa only [padded_scan_cons,List.headD_cons,Nat.add_zero,hHead] using hh
    have hRows : g=2 ∨ g=12 := by omega
    have hi : g/10≤1 := by omega
    have hp : (g+exitCarry G.reverse 0)%10=2+exitCarry G.reverse 0 := by
      rcases hRows with hg2|hg12
      · rw [hg2]
        exact Nat.mod_eq_of_lt (by omega)
      · have hc : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
        rcases hc with h0|h1
        · simp only [hg12,h0,Nat.reduceAdd,Nat.reduceMod]
        · simp only [hg12,h1,Nat.reduceAdd,Nat.reduceMod]
    have hNext : paddedScan G (g/10) 0 (2+exitCarry G.reverse 0) 7=V.tail := by
      have ht := congrArg List.tail hMap
      simpa only [padded_scan_cons,List.tail_cons,Nat.add_zero,hp] using ht
    simpa only [hNext] using small_tail_head G (g/10) (exitCarry G.reverse 0) hi hq

theorem phase53_last_fifteen_following_not_two
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat)
    (h : SeventeenLast53FifteenRightData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z) :
    V.headD 0≠2 := by
  intro hTwo
  let V0 := V.tail
  let Y := U.tail
  let b := exitCarry V0.reverse 1
  let s := exitCarry Y.reverse 0
  have hVword : V=2::V0 := head_word V 2 (by decide) hTwo
  have hV0 : bounded V0 := tail_bounded V h.earlier.bounded53_prefix
  have hY : bounded Y := tail_bounded U h.earlier.bounded55_prefix
  have hb : b≤1 := reverse_bit V0 1 hV0 (by decide)
  have hs : s≤1 := reverse_bit Y 0 hY (by decide)
  have hD4 : d=4 := by
    have hc := h.last53
    rcases h.earlier.rows with h10|h15|h12
    · omega
    · exact h15.1
    · omega
  have hUzero : exitCarry U.reverse 0=0 := by
    have hc := h.last53
    rcases h.earlier.rows with h10|h15|h12
    · omega
    · exact h15.2.1
    · omega
  have hBefore : Terminal16State ((5+10)::2::(V0++[15])) 5 := by
    simpa only [h.earlier.reverse_word53,h.last53,hVword,
      List.cons_append,Nat.reduceAdd] using h.earlier.right_state53
  have hState : Terminal16State (V0++[15]) 3 :=
    terminal16_excess_low_step (V0++[15]) 5 2 (by decide) (by decide) hBefore
  have hImageBit : exitCarry (aligned V 1 1).reverse 1≤1 :=
    reverse_bit (aligned V 1 1) 1 h.earlier.bounded54_prefix_image (by decide)
  have hMap54 : paddedScan (aligned V 1 1) 1 1
      (1+exitCarry (aligned V 1 1).reverse 1) 5=U := by
    have hm : (11+exitCarry (aligned V 1 1).reverse 1)%10=
        1+exitCarry (aligned V 1 1).reverse 1 := by omega
    simpa only [h.last53,h.target_reverse,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,hm] using h.earlier.full_tail54
  have hNextBit : exitCarry (aligned U 0 0).reverse 1≤1 :=
    reverse_bit (aligned U 0 0) 1 h.earlier.bounded56_prefix_image (by decide)
  have hMap56 : paddedScan (aligned U 0 0) 0 1
      (8+exitCarry (aligned U 0 0).reverse 1) 8=last57::P := by
    have hm : (8+exitCarry (aligned U 0 0).reverse 1)%10=
        8+exitCarry (aligned U 0 0).reverse 1 := Nat.mod_eq_of_lt (by omega)
    simpa only [hD4,hUzero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      hm,h.earlier.earlier.boundary58.reverse_word] using h.earlier.full_tail56
  let I := aligned V0 0 1
  have hVimage : aligned V 1 1=(5+b)::I := by
    simpa only [aligned_cons,
      two_aligned_head (exitCarry V0.reverse 1) hb,Nat.reduceAdd,Nat.reduceDiv,I,b]
      using congrArg (fun L : List Nat => aligned L 1 1) hVword
  have hI : bounded I := fun y hy => h.earlier.bounded54_prefix_image y
    (by rw [hVimage]; exact List.mem_cons_of_mem (5+b) hy)
  have hq := reverse_bit I 1 hI (by decide)
  have hWhole54 : exitCarry (aligned V 1 1).reverse 1=0 := by
    rw [hVimage,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using (five_arithmetic b (exitCarry I.reverse 1) hb hq).1
  have hUhead : U.headD 0=7+b := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap54
    rw [hWhole54,hVimage,padded_scan_cons] at hh
    have hValue : (6+b)+(1+0)=U.headD 0 := by
      simpa only [List.headD_cons,
        (five_arithmetic b (exitCarry I.reverse 1) hb hq).2.2.2] using hh
    omega
  have hUword : U=(7+b)::Y := head_word U (7+b) (by omega) hUhead
  let M := aligned Y 0 0
  have hUimage : aligned U 0 0=(14+2*b+s)::M := by
    simpa only [aligned_cons,Nat.add_zero,
      (seven_aligned_head b (exitCarry Y.reverse 0) hb hs).1,
      (seven_aligned_head b (exitCarry Y.reverse 0) hb hs).2,M,s]
      using congrArg (fun L : List Nat => aligned L 0 0) hUword
  have hM : bounded M := fun y hy => h.earlier.bounded56_prefix_image y
    (by rw [hUimage]; exact List.mem_cons_of_mem (14+2*b+s) hy)
  have hk := reverse_bit M 1 hM (by decide)
  have hWhole56 : exitCarry (aligned U 0 0).reverse 1=1 := by
    rw [hUimage,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using
        (fourteen_arithmetic b s (exitCarry M.reverse 1) hb hs hk).1
  have hn : last57=13+2*b+s := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap56
    rw [hWhole56,hUimage,padded_scan_cons] at hh
    have hm : (14+2*b+s)%10=4+2*b+s := by
      simpa only [Nat.add_zero] using
        (fourteen_arithmetic b s 0 hb hs (by decide)).2
    simp only [List.headD_cons,Nat.add_zero,hm] at hh
    omega
  obtain ⟨hbOne,hsOne,hSixteen,hPone⟩ :=
    following_sixteen b s last57 (exitCarry P.reverse 1) hb hs hn
      h.earlier.earlier.boundary58.rows
  have hFollowing54 : paddedScan I 0 1
      (6+exitCarry I.reverse 1) 5=Y := by
    have hh := hMap54
    rw [hWhole54,hVimage,padded_scan_cons,hUword] at hh
    have ht := (List.cons.inj hh).2
    simpa only [(five_arithmetic b (exitCarry I.reverse 1) hb hq).2.2.1,
      (five_arithmetic b (exitCarry I.reverse 1) hb hq).2.1,
      hbOne,Nat.reduceAdd] using ht
  have hFollowing56 : paddedScan M 1 1
      (7+exitCarry M.reverse 1) 8=P := by
    have hh := hMap56
    rw [hWhole56,hUimage,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    have hd : (14+2*b+s)/10=1 := by
      simpa only [Nat.add_zero] using
        (fourteen_arithmetic b s 0 hb hs (by decide)).1
    simpa only [Nat.add_zero,hd,
      (fourteen_arithmetic b s (exitCarry M.reverse 1) hb hs hk).2,
      hbOne,hsOne,Nat.reduceMul,Nat.reduceAdd] using ht
  have hPimage := h.earlier.earlier.boundary58.bounded_tail_image
  have hPimageBit := h.earlier.earlier.boundary58.image_tail_exit_bound
  have hFollowing58 : paddedScan (aligned P 1 1) 1 0
      (4+exitCarry (aligned P 1 1).reverse 0) 5=f::J := by
    simpa only [hSixteen,hPone,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub,
      Nat.reduceDiv,fourteen_mod _ hPimageBit,
      h.earlier.earlier.earlier.reverse_word59_tail]
      using h.earlier.earlier.boundary58.full_reverse_tail
  have hData : FifteenTwoFollowingData V0 Y P J f :=
    { bounded_source := hV0
      bounded_middle := hY
      bounded_target := h.earlier.earlier.boundary58.bounded_prefix
      bounded_last := h.earlier.earlier.earlier.bounded59_prefix
      bounded_image54 := hI
      bounded_image56 := hM
      bounded_image58 := hPimage
      state_source := hState
      reverse_source := hbOne
      reverse_middle := hsOne
      reverse_target := hPone
      nonempty_last := h.earlier.earlier.earlier.nonempty59_prefix
      last_rows := h.earlier.earlier.sixteen_predecessor_rows hSixteen
      full54 := hFollowing54
      full56 := hFollowing56
      full58 := hFollowing58 }
  have hForced := phase54_phase58_two_thirteen_complete V0 Y P J f hData
  have hThirteen : V.tail.headD 0=13 := by
    simpa only [V0,List.headD_cons] using
      congrArg (fun L : List Nat => L.headD 0) hForced.source_word
  have hUpper := zero_padding_two_tail_upper
    (aligned Z ((z+1)/10) 1) V h.excess.image_tail_bounded
      h.excess.full_tail_map hTwo
  omega

structure SeventeenLastFifteenOneTwoExcludedData
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat)
    (u v r s : Nat) (M : List Nat) : Prop where
  earlier : SeventeenLastFifteenOneExcludedData Q C D E F K R A B
    a f J H last57 last63 P T X d c x U V W z Z u v r s M
  following53_not_two : V.headD 0≠2
  nine_source_not_five : z=9 → Z.headD 0≠5

theorem phase53_last_fifteen_one_two_excluded_complete
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat)
    (u v r s : Nat) (M : List Nat)
    (h : SeventeenLastFifteenOneExcludedData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z u v r s M) :
    SeventeenLastFifteenOneTwoExcludedData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z u v r s M := by
  have hNotTwo := phase53_last_fifteen_following_not_two Q C D E F K R A B
    a f J H last57 last63 P T X d c x U V W z Z h.earlier.earlier
  refine
    { earlier := h
      following53_not_two := hNotTwo
      nine_source_not_five := ?_ }
  intro hz hFive
  let Z0 := Z.tail
  have hZword : Z=5::Z0 := head_word Z 5 (by decide) hFive
  have hZport : exitCarry Z0.reverse 1=1 := h.nine_five_following hz hFive
  have hImage : aligned Z 1 1=12::aligned Z0 0 1 := by
    simpa only [aligned_cons,hZport,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using congrArg (fun L : List Nat => aligned L 1 1) hZword
  have hMap : paddedScan (aligned Z 1 1) 0 0 0 7=V := by
    simpa only [hz,Nat.reduceAdd,Nat.reduceDiv] using
      h.earlier.earlier.excess.full_tail_map
  have hh := congrArg (fun L : List Nat => L.headD 0) hMap
  rw [hImage,padded_scan_cons] at hh
  have hVtwo : V.headD 0=2 := by
    simpa only [List.headD_cons,Nat.add_zero,Nat.reduceMod] using hh.symm
  exact hNotTwo hVtwo

#print axioms phase53_last_fifteen_following_not_two
#print axioms phase53_last_fifteen_one_two_excluded_complete

end PhaseFiftyThreeSeventeenLastFifteenTwoExclusion
end UniformCapLeftTailDynamics
