import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightClosingSixNextPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEdges
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixObstruction

/-! Exact whole prefixes and necessary ports in the same double-high branch.
The final shifted prefix keeps its appended nine; no zero-prefix exclusion
or new returning cap is asserted. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open ClosingSixCoupling ClosingSixDoubleHigh
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem opening_six_last (P : List Nat) (hP : bounded P)
    (hne : P≠[]) (hlast : P.getLastD 0=6) :
    (openingPrefix P).getLastD 0=9 := by
  have hs := opening_split_last P hne
  have hB : bounded P.dropLast := by
    intro y hy
    apply hP y
    rw [hs]
    exact List.mem_append_left _ hy
  have hb : exitCarry P.dropLast 1≤1 := exit_bound _ 1 (by decide) hB
  have hpout : exitCarry P 1=0 := by
    have he := congrArg (fun L : List Nat => exitCarry L 1) hs
    dsimp only at he
    rw [hlast,exit_append] at he
    change exitCarry P 1=(6+exitCarry P.dropLast 1)/10 at he
    have hz : (6+exitCarry P.dropLast 1)/10=0 := by omega
    exact he.trans hz
  have hhigh : digits P.reverse 1=7::digits P.dropLast.reverse 0 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits,hlast] using
      congrArg (fun L : List Nat => digits L.reverse 1) hs
  have hlastR : (openingPrefix P).getLastD 0 =
      (openingPrefix P).reverse.headD 0 := by
    simp only [List.getLastD_eq_getLast?,List.headD_eq_head?_getD,List.head?_reverse]
  rw [hlastR]
  unfold openingPrefix
  rw [List.reverse_zipWith (by simp [digits_length])]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_reverse,List.nil_append,List.singleton_append]
  rw [hhigh,hpout]
  rfl

private theorem aligned_one_last_le_seventeen (D : List Nat)
    (hD : bounded D) (hne : D≠[]) (hin : exitCarry D 1=1) :
    (N152CarrySeparation.NeutralRunInverse.aligned D 1 0).getLastD 0≤17 := by
  have hs := opening_split_last D hne
  let x := D.getLastD 0
  let b := exitCarry D.dropLast 1
  have hB : bounded D.dropLast := by
    intro y hy
    apply hD y
    rw [hs]
    exact List.mem_append_left _ hy
  have hx : x≤18 := by
    apply hD x
    rw [hs]
    simp [x]
  have hb : b≤1 := exit_bound _ 1 (by decide) hB
  have hq : (x+b)/10=1 := by
    rw [hs,exit_append] at hin
    exact hin
  have hform : N152CarrySeparation.NeutralRunInverse.aligned D 1 0 =
      N152CarrySeparation.NeutralRunInverse.aligned D.dropLast 1 (x/10)++
        [(x+b)%10+x%10] := by
    have he := congrArg
      (fun L : List Nat => N152CarrySeparation.NeutralRunInverse.aligned L 1 0) hs
    dsimp only at he
    rw [aligned_append] at he
    simpa [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,x,b]
      using he
  rw [hform,List.getLastD_concat]
  have hx9 : 9≤x := by omega
  by_cases he : x=9
  · rw [he] at hq ⊢
    have hb1 : b=1 := by omega
    simp [hb1]
  · have hx10 : 10≤x := by omega
    have hl : (x+b)%10=x+b-10 := by omega
    have hh : x%10=x-10 := by omega
    rw [hl,hh]
    omega

private theorem phase_two_prefix_port (A : List Nat)
    (hA : bounded A) (hin : exitCarry A 0=1)
    (hlast : A.getLastD 0≤17) (hC : bounded (phaseTwoPrefix A)) :
    (phaseTwoPrefix A).getLastD 0≤8 ∧ exitCarry (phaseTwoPrefix A) 1=0 := by
  have hne : A≠[] := by
    intro he
    rw [he] at hin
    change 0=1 at hin
    omega
  have hs := opening_split_last A hne
  have hB : bounded A.dropLast := by
    intro y hy
    apply hA y
    rw [hs]
    exact List.mem_append_left _ hy
  have hb : exitCarry A.dropLast 0≤1 := exit_bound _ 0 (by decide) hB
  have hq : (A.getLastD 0+exitCarry A.dropLast 0)/10=1 := by
    rw [hs,exit_append] at hin
    exact hin
  have hx9 : 9≤A.getLastD 0 := by omega
  have hhigh : digits A.reverse 1 =
      (A.getLastD 0+1)%10::
        digits A.dropLast.reverse ((A.getLastD 0+1)/10) := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits] using
      congrArg (fun L : List Nat => digits L.reverse 1) hs
  have hcLast : (phaseTwoPrefix A).getLastD 0=(A.getLastD 0+1)%10 := by
    have hr : (phaseTwoPrefix A).getLastD 0 =
        (phaseTwoPrefix A).reverse.headD 0 := by
      simp only [List.getLastD_eq_getLast?,List.headD_eq_head?_getD,List.head?_reverse]
    rw [hr]
    unfold phaseTwoPrefix
    rw [List.reverse_zipWith (by simp [digits_length])]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.reverse_reverse,List.nil_append,List.singleton_append]
    rw [hhigh]
    simp only [List.cons_append,List.zipWith_cons_cons,List.headD_cons,Nat.zero_add]
  have hsmall : (phaseTwoPrefix A).getLastD 0≤8 := by
    rw [hcLast]
    have hm : (A.getLastD 0+1)%10=A.getLastD 0-9 := by omega
    rw [hm]
    omega
  have hCne : phaseTwoPrefix A≠[] := by
    intro he
    have hl := congrArg List.length he
    simp [phaseTwoPrefix,digits_length] at hl
  have hCs := opening_split_last (phaseTwoPrefix A) hCne
  have hCd : bounded (phaseTwoPrefix A).dropLast := by
    intro y hy
    apply hC y
    rw [hCs]
    exact List.mem_append_left _ hy
  have hcb : exitCarry (phaseTwoPrefix A).dropLast 1≤1 :=
    exit_bound _ 1 (by decide) hCd
  refine ⟨hsmall,?_⟩
  have he := congrArg (fun L : List Nat => exitCarry L 1) hCs
  dsimp only at he
  rw [exit_append] at he
  have hz : ((phaseTwoPrefix A).getLastD 0+
      exitCarry (phaseTwoPrefix A).dropLast 1)/10=0 := by omega
  exact he.trans hz

private theorem phase5_fourteen_prefix_one
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hwidth : 5≤(Q 0).length) (V : List Nat)
    (hrow : Q 5=V++[14,10,10]) :
    exitCarry V 1=1 := by
  have h5 := h 5 (by decide)
  change Accept (leftFrame (tableFrame 5) 1 1 2)
    (Q 5++[10,10]) (Q 6++[2,2]) at h5
  have hV : bounded V := by
    intro y hy
    apply h5.1 y
    rw [hrow]
    exact List.mem_append_left _ (List.mem_append_left _ hy)
  have hk : exitCarry V 1≤1 := exit_bound V 1 (by decide) hV
  by_cases hk0 : exitCarry V 1=0
  · have hwQ5 : 4≤(Q 5).length := by
      rw [returning_left_constant_width 0 Q h 5 (by decide)]
      omega
    have hs : prefix3 (Q 5)=V ∧ tail2 (Q 5)=14 ∧
        tail1 (Q 5)=10 ∧ tail0 (Q 5)=10 := by
      rw [hrow]
      simpa using opening_append_tails V 14 10 10
    have ht5 := returning_three_tail 0 Q h hwidth 5 (by decide)
    change ThreeTailStep false false 10 (tail3 (Q 5)) (tail2 (Q 5))
      (tail1 (Q 5)) (tail0 (Q 5))
      (exitCarry (prefix4 (Q 5)) (tableFrame 5).lowIn)
      (tail2 (Q 6)) (tail1 (Q 6)) (tail0 (Q 6)) at ht5
    rw [hs.2.1,hs.2.2.1,hs.2.2.2] at ht5
    dsimp only [ThreeTailStep] at ht5
    rw [←prefix3_exit (Q 5) hwQ5 (tableFrame 5).lowIn,hs.1] at ht5
    have hl5 : (tableFrame 5).lowIn=1 := rfl
    rw [hl5,hk0] at ht5
    rcases ht5 with ⟨_,_,_,hp5,hw6⟩
    have hw69 : tail2 (Q 6)=9 := by
      change tail2 (Q 6)=9 at hw6
      exact hw6
    dsimp only [TwoTailStep] at hp5
    rcases hp5 with ⟨_,_,_,_,_,_,_,_,hx6,hz6⟩
    have hx62 := hx6 rfl
    change tail0 (Q 6)=2 at hx62
    change tail1 (Q 6)=2 at hz6
    exact False.elim ((returning_phase6_small_penultimate_third_ne_nine
      Q h hwidth (by omega) hx62) hw69)
  · omega

/-- Full phase-two through phase-five prefixes for the same double-high
opening. The final actual prefix is ninePrefix, with appended low digit9;
its required exit1 is retained as an obligation, not contradicted here. -/
theorem returning_left_root_eight_fifth_six_twelve_double_high
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[12,6,0,8,6,2])
    (hin1 : exitCarry (prefix5 (Q 1)) (tableFrame 1).lowIn=1)
    (hin2 : exitCarry (prefix5 (Q 2)) (tableFrame 2).lowIn=1) :
    let D := (prefix5 (Q 1)).dropLast
    let A := N152CarrySeparation.NeutralRunInverse.aligned D 1 0
    let C := phaseTwoPrefix A
    let U := N152CarrySeparation.NeutralRunInverse.aligned C 1 0
    let V := ninePrefix (U++[0]) (1+exitCarry (U++[0]).reverse 0)
    P0.getLastD 0=6 ∧
    prefix5 (Q 1)=D++[9] ∧ exitCarry D 1=1 ∧
    prefix5 (Q 2)=A++[9] ∧ exitCarry A 0=1 ∧ A.getLastD 0≤17 ∧
    Q 3=C++[0,4,12,16,16] ∧ C.getLastD 0≤8 ∧
    exitCarry C 1=0 ∧ exitCarry C.reverse 0=1 ∧
    Q 4=U++[0,9,5,14,14] ∧ exitCarry (U++[0]) 0=0 ∧
    Q 5=V++[14,10,10] ∧ exitCarry V 1=1 := by
  let D := (prefix5 (Q 1)).dropLast
  let A := N152CarrySeparation.NeutralRunInverse.aligned D 1 0
  let C := phaseTwoPrefix A
  let U := N152CarrySeparation.NeutralRunInverse.aligned C 1 0
  let V := ninePrefix (U++[0]) (1+exitCarry (U++[0]).reverse 0)
  have hnext := returning_left_root_eight_fifth_six_twelve_next_prefix
    Q h P0 hroot hin1
  have hr6 := hnext.2.2 hin2
  have hseven := returning_left_root_eight_fifth_six_twelve_seventh Q h P0 hroot
  obtain ⟨S,_,_,_,_,_,hrow1,hPB,hRB⟩ :=
    returning_left_root_eight_fifth_six_twelve_prefix_coupling Q h P0 hroot
  have hprefix1 : prefix5 (Q 1)=openingPrefix P0 := by
    rw [hrow1]
    simp [prefix5,prefix4,prefix3,List.dropLast_append_cons]
  have hRlast : (prefix5 (Q 1)).getLastD 0=9 := by
    rw [hprefix1]
    exact opening_six_last P0 hPB hseven.1 hr6
  have hRne : prefix5 (Q 1)≠[] := by
    intro he
    rw [he] at hRlast
    change 0=9 at hRlast
    omega
  have hRsplit : prefix5 (Q 1)=D++[9] := by
    have hs := opening_split_last (prefix5 (Q 1)) hRne
    rw [hRlast] at hs
    exact hs
  have hDb : bounded D := by
    intro y hy
    apply hRB y
    rw [←hprefix1,hRsplit]
    exact List.mem_append_left _ hy
  have hd : exitCarry D 1≤1 := exit_bound D 1 (by decide) hDb
  have hDexit : exitCarry D 1=1 := by
    have hh := hin1
    rw [hRsplit,exit_append] at hh
    change (9+exitCarry D 1)/10=1 at hh
    omega
  have hTsplit : prefix5 (Q 2)=A++[9] := by
    rw [hnext.1,hRsplit,aligned_append]
    simp [A,N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry,hDexit]
  have hrow1R : Q 1=prefix5 (Q 1)++[9,6,8,14,8] := by
    rw [hprefix1]
    exact hrow1
  have h1 := h 1 (by decide)
  change Accept (leftFrame (tableFrame 1) 0 4 8)
    (Q 1++[4,4]) (Q 2++[8,8]) at h1
  rw [hrow1R] at h1
  have hraw1 := phase1_nine_six_prefix (prefix5 (Q 1)) (Q 2) hin1
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h1)
  have hrow2 : Q 2=A++[9,9,13,17,8,17] := by
    have hh := hraw1.1
    rw [←hnext.1,hTsplit] at hh
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
  have h2 := h 2 (by decide)
  change Accept (leftFrame (tableFrame 2) 0 8 16)
    (Q 2++[8,8]) (Q 3++[16,16]) at h2
  have hAb : bounded A := by
    intro y hy
    apply h2.1 y
    rw [hrow2]
    exact List.mem_append_left _ (List.mem_append_left _ hy)
  have ha : exitCarry A 0≤1 := exit_bound A 0 (by decide) hAb
  have hAexit : exitCarry A 0=1 := by
    have hh := hin2
    rw [hTsplit,exit_append] at hh
    change (9+exitCarry A 0)/10=1 at hh
    omega
  have hDne : D≠[] := by
    intro he
    have hz : A=[] := by
      simp [A,he,N152CarrySeparation.NeutralRunInverse.aligned,digits]
    rw [hz] at hAexit
    change 0=1 at hAexit
    omega
  have hAlast : A.getLastD 0≤17 :=
    aligned_one_last_le_seventeen D hDb hDne hDexit
  have hrow3 : Q 3=C++[0,4,12,16,16] := by
    apply phase2_nine_nine_prefix A (Q 3) hAexit
    rw [hrow2] at h2
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h2
  have h3 := h 3 (by decide)
  change Accept (leftFrame (tableFrame 3) 1 7 14)
    (Q 3++[16,16]) (Q 4++[14,14]) at h3
  have hCb : bounded C := by
    intro y hy
    apply h3.1 y
    rw [hrow3]
    exact List.mem_append_left _ (List.mem_append_left _ hy)
  obtain ⟨hClast,hCexit⟩ := phase_two_prefix_port A hAb hAexit hAlast hCb
  have hraw3 := phase3_zero_four_prefix C (Q 4) hCexit
    (by
      rw [hrow3] at h3
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3)
  have hrow4 : Q 4=U++[0,9,5,14,14] := hraw3.1
  have hCrev : exitCarry C.reverse 0=1 := hraw3.2
  have h4 := h 4 (by decide)
  change Accept (leftFrame (tableFrame 4) 1 5 10)
    (Q 4++[14,14]) (Q 5++[10,10]) at h4
  have hUb : bounded U := by
    intro y hy
    apply h4.1 y
    rw [hrow4]
    exact List.mem_append_left _ (List.mem_append_left _ hy)
  have hu : exitCarry U 0≤1 := exit_bound U 0 (by decide) hUb
  have hPexit : exitCarry (U++[0]) 0=0 := by
    rw [exit_append]
    change (0+exitCarry U 0)/10=0
    omega
  have hrow5 : Q 5=V++[14,10,10] := by
    apply phase4_zero_nine_prefix (U++[0]) (Q 5) hPexit
    rw [hrow4] at h4
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h4
  have hwidth : 5≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hVexit := phase5_fourteen_prefix_one Q h hwidth V hrow5
  exact ⟨hr6,hRsplit,hDexit,hTsplit,hAexit,hAlast,
    hrow3,hClast,hCexit,hCrev,hrow4,hPexit,hrow5,hVexit⟩

theorem checked_left_root_eight_fifth_six_twelve_double_high
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : (rowFn rows) 0=P0++[12,6,0,8,6,2])
    (hin1 : exitCarry (prefix5 ((rowFn rows) 1)) (tableFrame 1).lowIn=1)
    (hin2 : exitCarry (prefix5 ((rowFn rows) 2)) (tableFrame 2).lowIn=1) :
    let D := (prefix5 ((rowFn rows) 1)).dropLast
    let A := N152CarrySeparation.NeutralRunInverse.aligned D 1 0
    let C := phaseTwoPrefix A
    let U := N152CarrySeparation.NeutralRunInverse.aligned C 1 0
    let V := ninePrefix (U++[0]) (1+exitCarry (U++[0]).reverse 0)
    P0.getLastD 0=6 ∧
    prefix5 ((rowFn rows) 1)=D++[9] ∧ exitCarry D 1=1 ∧
    prefix5 ((rowFn rows) 2)=A++[9] ∧ exitCarry A 0=1 ∧ A.getLastD 0≤17 ∧
    (rowFn rows) 3=C++[0,4,12,16,16] ∧ C.getLastD 0≤8 ∧
    exitCarry C 1=0 ∧ exitCarry C.reverse 0=1 ∧
    (rowFn rows) 4=U++[0,9,5,14,14] ∧ exitCarry (U++[0]) 0=0 ∧
    (rowFn rows) 5=V++[14,10,10] ∧ exitCarry V 1=1 :=
  returning_left_root_eight_fifth_six_twelve_double_high (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot hin1 hin2

#print axioms returning_left_root_eight_fifth_six_twelve_double_high
#print axioms checked_left_root_eight_fifth_six_twelve_double_high
end UniformCapLeftTailDynamics
