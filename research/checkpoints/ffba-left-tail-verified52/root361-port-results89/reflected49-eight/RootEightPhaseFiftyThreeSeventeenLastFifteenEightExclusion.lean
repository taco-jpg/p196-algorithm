import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenLastFifteenTwoExclusion

/-! The SAME last15 backward49 row cannot have first reflected coefficient8.
The complete50/state0 predecessor forces Z.head4; its literal state5 forces
the next reverse port1. Complete52 then forces V prefix0,9, which conflicts
with the actual full54/56 zero-port row. The full earlier records are retained.
SOURCE_ONLY_NOT_COMPILED. No whole last15 or head17 exclusion is claimed. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates PhaseTwentyTwentyFourSixTenSourcePeeling
open PaddedSixteenTwelveBackward
open PhaseFiftyThreeSeventeenExcessRightAncestry
open PhaseFiftyThreeSeventeenLastFifteenBeforeFifty
open PhaseFiftyThreeSeventeenLastFifteenTwoExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenLastFifteenEightExclusion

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
    (hW : W≠[]) (hh : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil => exact False.elim (hW rfl)
  | cons x X =>
    simp only [List.headD_cons] at hh
    simpa only [List.tail_cons,hh]

private theorem small_bit (q : Nat) (hq : q≤1) :
    q/10=0 ∧ q%10=q := by omega

private theorem ten_bit (q : Nat) (hq : q≤1) :
    (10+q)%10=q := by
  have hc : q=0 ∨ q=1 := by omega
  rcases hc with rfl|rfl <;> decide

private theorem eleven_bit (q : Nat) (hq : q≤1) :
    (11+q)%10=1+q := by
  have hc : q=0 ∨ q=1 := by omega
  rcases hc with rfl|rfl <;> decide

private theorem eight_bit (q : Nat) (hq : q≤1) :
    (8+q)%10=8+q := Nat.mod_eq_of_lt (by omega)

private theorem zero_image_arithmetic (b q : Nat) (hb : b≤1) (hq : q≤1) :
    (1+b+q)/10=0 ∧ (1+b+q)%10=1+b+q ∧
      (1+b+1)/10=0 ∧ (1+b+1)%10=2+b := by
  have hbc : b=0 ∨ b=1 := by omega
  have hqc : q=0 ∨ q=1 := by omega
  rcases hbc with rfl|rfl <;> rcases hqc with rfl|rfl <;> decide

private theorem three_image_arithmetic (b s : Nat) (hb : b≤1) (hs : s≤1) :
    (3+b)%10+(3+b+s)%10=6+2*b+s ∧ (3+b)/10=0 := by
  have hbc : b=0 ∨ b=1 := by omega
  have hsc : s=0 ∨ s=1 := by omega
  rcases hbc with rfl|rfl <;> rcases hsc with rfl|rfl <;> decide

private theorem zero_following_rows (b s k n : Nat)
    (hb : b≤1) (hs : s≤1) (hk : k≤1)
    (hEq : (6+2*b+s)%10+8+(6+2*b+s+k)/10=n)
    (hRows : n=12 ∨ n=16) : b=1 ∧ s=0 ∧ n=16 := by
  have hbc : b=0 ∨ b=1 := by omega
  have hsc : s=0 ∨ s=1 := by omega
  have hkc : k=0 ∨ k=1 := by omega
  rcases hbc with rfl|rfl <;> rcases hsc with rfl|rfl <;>
    rcases hkc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod,Nat.reduceDiv] at hEq <;>
    rcases hRows with hRows|hRows <;> omega

private theorem zero_following_complete
    (V A U P : List Nat) (n : Nat)
    (hV : bounded V) (hU : bounded U)
    (hI : bounded (aligned V 1 1)) (hJ : bounded (aligned U 0 0))
    (hVword : V=0::A)
    (h54 : paddedScan (aligned V 1 1) 1 1
      (1+exitCarry (aligned V 1 1).reverse 1) 5=U)
    (h56 : paddedScan (aligned U 0 0) 0 1
      (8+exitCarry (aligned U 0 0).reverse 1) 8=n::P)
    (hRows : n=12 ∨ n=16) :
    ∃ U0, U=4::U0 ∧ bounded U0 ∧ exitCarry U0.reverse 0=0 ∧
      exitCarry A.reverse 1=1 ∧ bounded (aligned A 0 1) ∧
      paddedScan (aligned A 0 1) 0 1
        (2+exitCarry (aligned A 0 1).reverse 1) 5=U0 := by
  have hA : bounded A := fun x hx => hV x
    (by rw [hVword]; exact List.mem_cons_of_mem 0 hx)
  let b := exitCarry A.reverse 1
  have hb : b≤1 := reverse_bit A 1 hA (by decide)
  let I := aligned A 0 1
  have hImage : aligned V 1 1=(1+b)::I := by
    have hm : b%10=b := (small_bit b hb).2
    simpa only [aligned_cons,Nat.zero_add,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,hm,b,I] using congrArg (fun L : List Nat => aligned L 1 1) hVword
  have hIb : bounded I := fun x hx => hI x
    (by rw [hImage]; exact List.mem_cons_of_mem (1+b) hx)
  have hq := reverse_bit I 1 hIb (by decide)
  have hWhole : exitCarry (aligned V 1 1).reverse 1=0 := by
    rw [hImage,List.reverse_cons,exit_append] <;>
      simpa only [exitCarry] using (zero_image_arithmetic b _ hb hq).1
  let U0 := U.tail
  have hUhead : U.headD 0=3+b := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h54
    rw [hWhole,hImage,padded_scan_cons] at hh
    have hm := (zero_image_arithmetic b (exitCarry I.reverse 1) hb hq).2.2.2
    simp only [List.headD_cons,hm,Nat.reduceAdd] at hh
    omega
  have hUne : U≠[] := by
    intro hn
    simp only [hn,List.headD_nil] at hUhead
    omega
  have hUword : U=(3+b)::U0 := head_word U (3+b) hUne hUhead
  have hU0 : bounded U0 := tail_bounded U hU
  let s := exitCarry U0.reverse 0
  have hs : s≤1 := reverse_bit U0 0 hU0 (by decide)
  let J := aligned U0 0 0
  have hNextImage : aligned U 0 0=(6+2*b+s)::J := by
    simpa only [aligned_cons,Nat.add_zero,
      (three_image_arithmetic b s hb hs).1,
      (three_image_arithmetic b s hb hs).2,s,J]
      using congrArg (fun L : List Nat => aligned L 0 0) hUword
  have hJb : bounded J := fun x hx => hJ x
    (by rw [hNextImage]; exact List.mem_cons_of_mem (6+2*b+s) hx)
  have hk := reverse_bit J 1 hJb (by decide)
  have hNextPort : exitCarry (aligned U 0 0).reverse 1=
      (6+2*b+s+exitCarry J.reverse 1)/10 := by
    rw [hNextImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hn : (6+2*b+s)%10+8+
      (6+2*b+s+exitCarry J.reverse 1)/10=n := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h56
    rw [hNextPort,hNextImage,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
  obtain ⟨hb1,hs0,_⟩ := zero_following_rows b s (exitCarry J.reverse 1) n hb hs hk hn hRows
  have hUfour : U=4::U0 := by simpa only [hb1,Nat.reduceAdd] using hUword
  have hCut : paddedScan I 0 1 (2+exitCarry I.reverse 1) 5=U0 := by
    have hh := h54
    rw [hWhole,hImage,padded_scan_cons,hUword] at hh
    have ht := (List.cons.inj hh).2
    simpa only [(zero_image_arithmetic b (exitCarry I.reverse 1) hb hq).2.1,
      (zero_image_arithmetic b (exitCarry I.reverse 1) hb hq).2.2.1,hb1,
      Nat.reduceAdd] using ht
  exact ⟨U0,hUfour,hU0,hs0,hb1,hIb,hCut⟩

private theorem positive_aligned_head_upper (x s : Nat)
    (hx : x≤18) (hs : s≤1) (hr : (x+s)/10=1) :
    x%10+(x+s)%10≤17 := by
  have hxc : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨
      x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by omega
  have hsc : s=0 ∨ s=1 := by omega
  rcases hxc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hsc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hr ⊢ <;> omega

private theorem positive_output_nine (g q a b : Nat)
    (hg : g≤17) (hq : q≤1) (hb : b≤1)
    (he : a=(g+1)%10+(g+q)/10) (hr : (a+b)/10=1) : a=9 := by
  have hgc : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 ∨
      g=7 ∨ g=8 ∨ g=9 ∨ g=10 ∨ g=11 ∨ g=12 ∨ g=13 ∨
      g=14 ∨ g=15 ∨ g=16 ∨ g=17 := by omega
  have hqc : q=0 ∨ q=1 := by omega
  rcases hgc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hqc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at he <;> omega

private theorem aligned_positive_target_nine
    (Y A : List Nat) (hY : bounded Y) (hI : bounded (aligned Y 0 1))
    (hA : bounded A) (hYr : exitCarry Y.reverse 1=1)
    (hAr : exitCarry A.reverse 1=1)
    (hMap : paddedScan (aligned Y 0 1) 1 0
      (exitCarry (aligned Y 0 1).reverse 0) 7=A) : A.headD 0=9 := by
  cases Y with
  | nil =>
    change ([8] : List Nat)=A at hMap
    have hAword : A=[8] := hMap.symm
    have hBad : (0:Nat)=1 := by
      simpa only [hAword,List.reverse_cons,List.reverse_nil,List.nil_append,
        exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hAr
    exact False.elim ((by decide : ¬((0:Nat)=1)) hBad)
  | cons x T =>
    have hx : x≤18 := hY x (List.mem_cons_self ..)
    have hT : bounded T := fun y hy => hY y (List.mem_cons_of_mem x hy)
    have hs := reverse_bit T 1 hT (by decide)
    have hSource : (x+exitCarry T.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hYr
    let g := x%10+(x+exitCarry T.reverse 1)%10
    let G := aligned T (x/10) 1
    have hImage : aligned (x::T) 0 1=g::G := by
      simp only [aligned_cons,Nat.add_zero,g,G]
    have hG : bounded G := fun y hy => hI y
      (by rw [hImage]; exact List.mem_cons_of_mem g hy)
    have hq := reverse_bit G 0 hG (by decide)
    have hg : g≤17 := positive_aligned_head_upper x (exitCarry T.reverse 1) hx hs hSource
    have hWhole : exitCarry (aligned (x::T) 0 1).reverse 0=
        (g+exitCarry G.reverse 0)/10 := by
      rw [hImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
    let a := (g+1)%10+(g+exitCarry G.reverse 0)/10
    let B := paddedScan G ((g+1)/10) 0 ((g+exitCarry G.reverse 0)%10) 7
    have hWord : A=a::B := by
      rw [hWhole,hImage,padded_scan_cons] at hMap
      exact hMap.symm
    have hB : bounded B := fun y hy => hA y
      (by rw [hWord]; exact List.mem_cons_of_mem a hy)
    have hb := reverse_bit B 1 hB (by decide)
    have hOut : (a+exitCarry B.reverse 1)/10=1 := by
      simpa only [hWord,List.reverse_cons,exit_append,exitCarry] using hAr
    have ha : a=9 := positive_output_nine g (exitCarry G.reverse 0) a
      (exitCarry B.reverse 1) hg hq hb rfl hOut
    simpa only [hWord,List.headD_cons] using ha

private theorem nine_zero_tail_impossible
    (A U : List Nat) (hA : bounded A) (hU : bounded U)
    (hAr : exitCarry A.reverse 1=1) (hAh : A.headD 0=9)
    (hUr : exitCarry U.reverse 0=0)
    (hMap : paddedScan (aligned A 0 1) 0 1
      (2+exitCarry (aligned A 0 1).reverse 1) 5=U) : False := by
  have hAne : A≠[] := by
    intro hn
    simp only [hn,List.headD_nil] at hAh
    omega
  let W := A.tail
  have hWord : A=9::W := head_word A 9 hAne hAh
  have hW : bounded W := tail_bounded A hA
  have hb := reverse_bit W 1 hW (by decide)
  have hEq : (9+exitCarry W.reverse 1)/10=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry] using hAr
  have hWr : exitCarry W.reverse 1=1 := by omega
  have hImage : aligned A 0 1=9::aligned W 0 1 := by
    simpa only [aligned_cons,hWr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using congrArg (fun L : List Nat => aligned L 0 1) hWord
  have hLower : 11≤U.headD 0 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hImage,padded_scan_cons] at hh
    simp only [List.headD_cons,Nat.add_zero,Nat.reduceMod] at hh
    omega
  cases U with
  | nil => simp only [List.headD_nil] at hLower; omega
  | cons u T =>
    have hEqU : (u+exitCarry T.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hUr
    simp only [List.headD_cons] at hLower
    omega


private theorem eight_predecessor_target_four
    (N Z : List Nat) (hN : bounded N) (hI : bounded (aligned N 0 1))
    (hNne : N≠[]) (hNr : exitCarry N.reverse 1=1)
    (hState : Terminal16State (N++[10]) 0)
    (hZne : Z≠[]) (hNotFive : Z.headD 0≠5)
    (hMap : paddedScan (aligned N 0 1) 1 0
      (4+exitCarry (aligned N 0 1).reverse 0) 1=Z++[13,14,7]) :
    Z.headD 0=4 := by
  obtain ⟨n,S,hNword⟩ := List.exists_cons_of_ne_nil hNne
  obtain ⟨z,Y,hZword⟩ := List.exists_cons_of_ne_nil hZne
  have hS : bounded S := fun x hx => hN x
    (by rw [hNword]; exact List.mem_cons_of_mem n hx)
  have hs := reverse_bit S 1 hS (by decide)
  have hn10 : n≤10 := by
    simpa only [hNword,List.cons_append,List.headD_cons,Nat.reduceAdd] using
      (terminal16_head_bounds (N++[10]) 0 hState).2
  have hNrEq : (n+exitCarry S.reverse 1)/10=1 := by
    simpa only [hNword,List.reverse_cons,exit_append,exitCarry] using hNr
  have hnCases : n=9 ∨ n=10 := by omega
  let g := n%10+(n+exitCarry S.reverse 1)%10
  let G := aligned S (n/10) 1
  have hImage : aligned N 0 1=g::G := by
    simp only [hNword,aligned_cons,Nat.add_zero,g,G]
  have hG : bounded G := fun x hx => hI x
    (by rw [hImage]; exact List.mem_cons_of_mem g hx)
  have hq := reverse_bit G 0 hG (by decide)
  have hWhole : exitCarry (aligned N 0 1).reverse 0=
      (g+exitCarry G.reverse 0)/10 := by
    rw [hImage,List.reverse_cons,exit_append] <;> simp only [exitCarry]
  have hFirst : (g+1)%10+4+(g+exitCarry G.reverse 0)/10=z := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hWhole,hImage,padded_scan_cons,hZword,List.cons_append] at hh
    simpa only [List.headD_cons,Nat.add_assoc] using hh
  have hzNotFive : z≠5 := by simpa only [hZword,List.headD_cons] using hNotFive
  rcases hnCases with hn9|hnTen
  · have hs1 : exitCarry S.reverse 1=1 := by omega
    have he : 4+(9+exitCarry G.reverse 0)/10=z := by
      simpa only [g,hn9,hs1,Nat.reduceAdd,Nat.reduceMod] using hFirst
    have hz4 : z=4 := by omega
    simpa only [hZword,List.headD_cons] using hz4
  · have hs0 : exitCarry S.reverse 1=0 := by
      by_cases hs1 : exitCarry S.reverse 1=1
      · have hTail : bounded (S++[10]) := by
          intro x hx
          rcases List.mem_append.mp hx with hx|hx
          · exact hS x hx
          · rcases List.mem_cons.mp hx with rfl|hx
            · decide
            · cases hx
        have hTailReverse : exitCarry (S++[10]).reverse 1=1 := by
          simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
            List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hs1
        have hTenState : Terminal16State (10::(S++[10])) 0 := by
          simpa only [hNword,hnTen,List.cons_append] using hState
        exact False.elim (terminal16_excess_reverse_impossible (S++[10]) 0
          hTenState hTail hTailReverse)
      · omega
    have hz5 : z=5 := by
      simpa only [g,hnTen,hs0,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add,
        (small_bit (exitCarry G.reverse 0) hq).1] using hFirst.symm
    exact False.elim (hzNotFive hz5)

theorem phase53_last_fifteen_reflected49_not_eight
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat)
    (u v r s : Nat) (M : List Nat)
    (h : SeventeenLastFifteenOneTwoExcludedData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z u v r s M) :
    u≠8 := by
  intro hu8
  have hBefore := h.earlier.earlier
  have hRight := hBefore.earlier
  have hBackward := hRight.earlier
  have hPaired := hBackward.earlier
  obtain ⟨N,hN,_⟩ := hBefore.eight_continuation hu8
  have hz : z=9 := hN.target_nine
  have hZfour : Z.headD 0=4 :=
    eight_predecessor_target_four N Z hN.bounded_tail hN.image_bounded
      hN.tail_nonempty hN.reverse_tail hN.terminal_state
      hRight.excess.tail_nonempty (h.nine_source_not_five hz) hN.complete_residual
  let Y := Z.tail
  have hZword : Z=4::Y := head_word Z 4 hRight.excess.tail_nonempty hZfour
  have hY : bounded Y := tail_bounded Z hRight.excess.tail_bounded
  have hy := reverse_bit Y 1 hY (by decide)
  have hDeficit : Terminal16State ((5-1)::(Y++[13,14,14])) 5 := by
    simpa only [hz,hZword,List.cons_append,Nat.reduceSub] using hRight.excess.tail_state
  have hYr : exitCarry Y.reverse 1=1 := by
    by_cases hy0 : exitCarry Y.reverse 1=0
    · have hTailZero : exitCarry (Y++[13,14,14]).reverse 1=0 := by
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hy0
      exact False.elim (terminal16_deficit_reverse_zero_impossible
        (Y++[13,14,14]) 5 (by decide) hDeficit hTailZero)
    · omega
  have hZimage : aligned Z 1 1=10::aligned Y 0 1 := by
    simpa only [aligned_cons,hYr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
      using congrArg (fun L : List Nat => aligned L 1 1) hZword
  have hZimageBound : bounded (aligned Z 1 1) := by
    simpa only [hz,Nat.reduceAdd,Nat.reduceDiv] using hRight.excess.image_tail_bounded
  have hYimage : bounded (aligned Y 0 1) := fun q hq => hZimageBound q
    (by rw [hZimage]; exact List.mem_cons_of_mem 10 hq)
  have hYq := reverse_bit (aligned Y 0 1) 0 hYimage (by decide)
  have hMap52 : paddedScan (aligned Z 1 1) 0 0 0 7=V := by
    simpa only [hz,Nat.reduceAdd,Nat.reduceDiv] using hRight.excess.full_tail_map
  have hVzero : V.headD 0=0 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap52
    rw [hZimage,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero,Nat.reduceMod] using hh.symm
  let V0 := V.tail
  have hVword : V=0::V0 := head_word V 0 hRight.excess.target_nonempty hVzero
  have hV0 : bounded V0 := tail_bounded V hBackward.bounded53_prefix
  have hTail52 : paddedScan (aligned Y 0 1) 1 0
      (exitCarry (aligned Y 0 1).reverse 0) 7=V0 := by
    have hh := hMap52
    rw [hZimage,padded_scan_cons,hVword] at hh
    have ht := (List.cons.inj hh).2
    simpa only [Nat.add_zero,Nat.reduceDiv,ten_bit _ hYq] using ht
  have hd4 : d=4 := by
    have hc := hRight.last53
    rcases hBackward.rows with h10|h15|h12
    · omega
    · exact h15.1
    · omega
  have hUzero : exitCarry U.reverse 0=0 := by
    have hc := hRight.last53
    rcases hBackward.rows with h10|h15|h12
    · omega
    · exact h15.2.1
    · omega
  have hImage54Bit := reverse_bit (aligned V 1 1) 1
    hBackward.bounded54_prefix_image (by decide)
  have h54 : paddedScan (aligned V 1 1) 1 1
      (1+exitCarry (aligned V 1 1).reverse 1) 5=U := by
    simpa only [hRight.last53,hRight.target_reverse,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv,eleven_bit _ hImage54Bit] using hBackward.full_tail54
  have hImage56Bit := reverse_bit (aligned U 0 0) 1
    hBackward.bounded56_prefix_image (by decide)
  have h56 : paddedScan (aligned U 0 0) 0 1
      (8+exitCarry (aligned U 0 0).reverse 1) 8=last57::P := by
    simpa only [hd4,hUzero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      eight_bit _ hImage56Bit,hPaired.boundary58.reverse_word] using hBackward.full_tail56
  have hRows : last57=12 ∨ last57=16 := by
    rcases hPaired.boundary58.rows with h12|h16
    · exact Or.inl h12.1
    · exact Or.inr h16.1
  obtain ⟨U0,hUword,hU0,hU0r,hV0r,hV0image,hCut54⟩ :=
    zero_following_complete V V0 U P last57
      hBackward.bounded53_prefix hBackward.bounded55_prefix
      hBackward.bounded54_prefix_image hBackward.bounded56_prefix_image
      hVword h54 h56 hRows
  have hVnine : V0.headD 0=9 :=
    aligned_positive_target_nine Y V0 hY hYimage hV0 hYr hV0r hTail52
  exact nine_zero_tail_impossible V0 U0 hV0 hU0 hV0r hVnine hU0r hCut54

structure SeventeenLastFifteenReflected49FourData
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat)
    (u v r s : Nat) (M : List Nat) : Prop where
  earlier : SeventeenLastFifteenOneTwoExcludedData Q C D E F K R A B
    a f J H last57 last63 P T X d c x U V W z Z u v r s M
  reflected_first49_four : u=4
  reflected_word49 : (Q 49).reverse=4::v::M

theorem phase53_last_fifteen_reflected49_four_complete
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) (z : Nat) (Z : List Nat)
    (u v r s : Nat) (M : List Nat)
    (h : SeventeenLastFifteenOneTwoExcludedData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z u v r s M) :
    SeventeenLastFifteenReflected49FourData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W z Z u v r s M := by
  have hNotEight := phase53_last_fifteen_reflected49_not_eight Q C D E F K R A B
    a f J H last57 last63 P T X d c x U V W z Z u v r s M h
  have hBefore := h.earlier.earlier
  have hu4 : u=4 := by
    rcases hBefore.backward.rows with h2|h6|h12
    · exact h2.1
    · exact h6.1
    · exact False.elim (hNotEight h12.1)
  have hWord : (Q 49).reverse=4::v::M := by
    simpa only [hu4] using hBefore.backward.source_word
  exact
    { earlier := h
      reflected_first49_four := hu4
      reflected_word49 := hWord }

#print axioms phase53_last_fifteen_reflected49_not_eight
#print axioms phase53_last_fifteen_reflected49_four_complete
end PhaseFiftyThreeSeventeenLastFifteenEightExclusion
end UniformCapLeftTailDynamics
