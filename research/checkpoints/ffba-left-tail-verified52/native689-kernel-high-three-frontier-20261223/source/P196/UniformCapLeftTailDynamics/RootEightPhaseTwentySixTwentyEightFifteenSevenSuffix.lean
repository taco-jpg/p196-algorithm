import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! The complete phase26/28 maps link the SAME eight-cell suffixes.
Only fixed-prefix normalization and bounded carry equations are used.
No finite prefix certificate or accepted proof is replayed.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightFifteenSevenSuffix

theorem phase26_fifteen_aligned_prefix
    (W : List Nat) (hW : bounded W) :
    aligned (5::9::10::11::10::11::15::7::W) 0 0 =
      11::9::1::4::2::4::11::(15+exitCarry W.reverse 0)::aligned W 0 0 := by
  have hr : exitCarry W.reverse 0≤1 := exit_bound W.reverse 0 (by decide)
    (fun a ha => hW a (List.mem_reverse.mp ha))
  have hq : (7+exitCarry W.reverse 0)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hm : (7+exitCarry W.reverse 0)%10=7+exitCarry W.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have ha : 8+(7+exitCarry W.reverse 0)=15+exitCarry W.reverse 0 := by omega
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,
    hq,hm,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,ha]

theorem phase26_fifteen_scan_prefix
    (N : List Nat) (r : Nat) (hN : bounded N) (hr : r≤1) :
    paddedScan (11::9::1::4::2::4::11::(15+r)::N) 0 0 0 8 =
      1::1::11::5::6::6::6::(8+r)::
        paddedScan N 1 0 (5+r+exitCarry N.reverse 0) 8 := by
  have hs : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun a ha => hN a (List.mem_reverse.mp ha))
  have hq : (15+r+exitCarry N.reverse 0)/10=1 := by omega
  have hm : (15+r+exitCarry N.reverse 0)%10=5+r+exitCarry N.reverse 0 := by omega
  have hq1 : (15+r+1)/10=1 := by omega
  have hm1 : (15+r+1)%10=6+r := by omega
  have ha : (6+r)+2=8+r := by omega
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
    hq,hm,hq1,hm1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,ha]

theorem phase26_fifteen_suffix
    (W Y : List Nat) (hW : bounded W)
    (hN : bounded (aligned W 0 0))
    (h26 : paddedScan
      (aligned (5::9::10::11::10::11::15::7::W) 0 0) 0 0 0 8 =
      (1::1::11::5::6::6::6::9::Y)++[16]) :
    exitCarry W.reverse 0=1 ∧
      Y++[16]=phase38Scan (aligned W 0 0) 1
        (6+exitCarry (aligned W 0 0).reverse 0) ∧
      Terminal16State Y 7 := by
  have hr : exitCarry W.reverse 0≤1 := exit_bound W.reverse 0 (by decide)
    (fun a ha => hW a (List.mem_reverse.mp ha))
  have he := h26
  rw [phase26_fifteen_aligned_prefix W hW,
    phase26_fifteen_scan_prefix (aligned W 0 0) _ hN hr] at he
  have hcell := congrArg
    (fun A : List Nat => A.tail.tail.tail.tail.tail.tail.tail.headD 0) he
  have hr1 : exitCarry W.reverse 0=1 := by
    simp only [List.cons_append,List.tail_cons,List.headD_cons] at hcell
    omega
  have htail := congrArg
    (fun A : List Nat => A.tail.tail.tail.tail.tail.tail.tail.tail) he
  have hmap : Y++[16]=phase38Scan (aligned W 0 0) 1
      (6+exitCarry (aligned W 0 0).reverse 0) := by
    change Y++[16]=paddedScan (aligned W 0 0) 1 0
      (6+exitCarry (aligned W 0 0).reverse 0) 8
    simpa only [List.cons_append,List.tail_cons,hr1,Nat.reduceAdd] using htail.symm
  exact ⟨hr1,hmap,aligned W 0 0,1,
    6+exitCarry (aligned W 0 0).reverse 0,hN,by decide,by omega,hmap⟩

private theorem phase28_low_aligned_prefix
    (Y : List Nat) (hr : exitCarry Y.reverse 1=0) :
    aligned (1::1::11::5::6::6::6::9::Y) 1 1 =
      3::3::2::11::12::12::12::18::aligned Y 0 1 := by
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,
    hr,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

private theorem phase28_high_aligned_prefix
    (Y : List Nat) (hr : exitCarry Y.reverse 1=1) :
    aligned (1::1::11::5::6::6::6::9::Y) 1 1 =
      3::3::2::11::12::12::13::9::aligned Y 0 1 := by
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,
    hr,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem phase28_low_prefix_suffix
    (Y R : List Nat) (hY : bounded Y)
    (hK : bounded (aligned Y 0 1))
    (h28 : paddedScan
      (aligned (1::1::11::5::6::6::6::9::Y) 1 1) 0 1
        (7+exitCarry
          (aligned (1::1::11::5::6::6::6::9::Y) 1 1).reverse 1) 4 =
      (10::6::5::4::5::6::6::12::R)++[10]) :
    exitCarry Y.reverse 1=0 ∧
      R++[10]=paddedScan (aligned Y 0 1) 1 1
        (8+exitCarry (aligned Y 0 1).reverse 1) 4 := by
  have ht : exitCarry Y.reverse 1≤1 := exit_bound Y.reverse 1 (by decide)
    (fun a ha => hY a (List.mem_reverse.mp ha))
  let K := aligned Y 0 1
  have hu : exitCarry K.reverse 1≤1 := exit_bound K.reverse 1 (by decide)
    (fun a ha => hK a (List.mem_reverse.mp ha))
  have hYr : exitCarry Y.reverse 1=0 := by
    by_cases h0 : exitCarry Y.reverse 1=0
    · exact h0
    · have h1 : exitCarry Y.reverse 1=1 := by omega
      have hq9 : (9+exitCarry K.reverse 1)/10≤1 := by omega
      have hq13 : (13+(9+exitCarry K.reverse 1)/10)/10=1 := by omega
      have he := h28
      rw [phase28_high_aligned_prefix Y h1] at he
      change paddedScan (3::3::2::11::12::12::13::9::K) 0 1
        (7+exitCarry (3::3::2::11::12::12::13::9::K).reverse 1) 4 =
        (10::6::5::4::5::6::6::12::R)++[10] at he
      have hh := congrArg
        (fun A : List Nat => A.tail.tail.tail.tail.tail.tail.headD 0) he
      have hbad : (7 : Nat)=6 := by
        simpa only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hq13,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
          List.cons_append,List.tail_cons,List.headD_cons] using hh
      omega
  have hq18 : (18+exitCarry K.reverse 1)/10=1 := by omega
  have hm18 : (18+exitCarry K.reverse 1)%10=8+exitCarry K.reverse 1 := by omega
  have he := h28
  rw [phase28_low_aligned_prefix Y hYr] at he
  change paddedScan (3::3::2::11::12::12::12::18::K) 0 1
    (7+exitCarry (3::3::2::11::12::12::12::18::K).reverse 1) 4 =
    (10::6::5::4::5::6::6::12::R)++[10] at he
  have htail := congrArg
    (fun A : List Nat => A.tail.tail.tail.tail.tail.tail.tail.tail) he
  have hmap : R++[10]=paddedScan K 1 1 (8+exitCarry K.reverse 1) 4 := by
    simpa only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      hq18,hm18,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      List.cons_append,List.tail_cons] using htail.symm
  exact ⟨hYr,hmap⟩

theorem phase26_fifteen_suffix_head_bounds
    (W Y : List Nat) (hW : bounded W)
    (hN : bounded (aligned W 0 0))
    (hWr : exitCarry W.reverse 0=1)
    (hYr : exitCarry Y.reverse 1=0)
    (hmap : Y++[16]=phase38Scan (aligned W 0 0) 1
      (6+exitCarry (aligned W 0 0).reverse 0)) :
    W≠[] ∧ 9≤W.headD 0 ∧ W.headD 0≤15 := by
  have hYhead : (Y++[16]).headD 0≤9 := by
    cases Y with
    | nil =>
      have hbad : (1 : Nat)=0 := by
        simpa only [List.reverse_nil,exitCarry] using hYr
      omega
    | cons y Z =>
      have hq : (y+exitCarry Z.reverse 1)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hYr
      simpa only [List.cons_append,List.headD_cons] using (show y≤9 by omega)
  cases W with
  | nil =>
    have hbad : (0 : Nat)=1 := by
      simpa only [List.reverse_nil,exitCarry] using hWr
    omega
  | cons w A =>
    have hw : w≤18 := hW w List.mem_cons_self
    have hA : bounded A := fun a ha => hW a (List.mem_cons_of_mem w ha)
    let q := exitCarry A.reverse 0
    have hq : q≤1 := exit_bound A.reverse 0 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hquot : (w+q)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hWr
    have hw9 : 9≤w := by omega
    let a := w%10+(w+q)%10
    let N := aligned A (w/10) 0
    have hword : aligned (w::A) 0 0=a::N := by
      simp only [aligned_cons,Nat.add_zero,a,N,q]
    have hNb : bounded N := by
      intro x hx
      apply hN x
      rw [hword]
      exact List.mem_cons_of_mem a hx
    let s := exitCarry N.reverse 0
    have hs : s≤1 := exit_bound N.reverse 0 (by decide)
      (fun x hx => hNb x (List.mem_reverse.mp hx))
    have hh := congrArg (fun Z : List Nat => Z.headD 0) hmap
    have hformula : (Y++[16]).headD 0=(a+1)%10+(6+(a+s)/10) := by
      change (Y++[16]).headD 0=
        (paddedScan (aligned (w::A) 0 0) 1 0
          (6+exitCarry (aligned (w::A) 0 0).reverse 0) 8).headD 0 at hh
      rw [hword] at hh
      simpa only [padded_scan_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,s] using hh
    have hw15 : w≤15 := by
      by_cases h15 : w≤15
      · exact h15
      · have hw16 : 16≤w := by omega
        have hm0 : w%10=w-10 := by omega
        have hm1 : (w+q)%10=w+q-10 := by omega
        have halin : a+20=2*w+q := by
          dsimp only [a]
          rw [hm0,hm1]
          omega
        have ha12 : 12≤a := by omega
        have ha17 : a≤17 := by omega
        have ham : (a+1)%10=a-9 := by omega
        have haq : (a+s)/10=1 := by omega
        rw [ham,haq] at hformula
        omega
    exact ⟨by simp,by simpa only [List.headD_cons] using hw9,
      by simpa only [List.headD_cons] using hw15⟩

theorem phase26_phase28_fifteen_complete_suffix
    (W Y R : List Nat) (hW : bounded W) (hY : bounded Y)
    (hN : bounded (aligned W 0 0)) (hK : bounded (aligned Y 0 1))
    (h26 : paddedScan
      (aligned (5::9::10::11::10::11::15::7::W) 0 0) 0 0 0 8 =
      (1::1::11::5::6::6::6::9::Y)++[16])
    (h28 : paddedScan
      (aligned (1::1::11::5::6::6::6::9::Y) 1 1) 0 1
        (7+exitCarry
          (aligned (1::1::11::5::6::6::6::9::Y) 1 1).reverse 1) 4 =
      (10::6::5::4::5::6::6::12::R)++[10]) :
    (paddedScan
      (aligned (5::9::10::11::10::11::15::7::W) 0 0) 0 0 0 8 =
      (1::1::11::5::6::6::6::9::Y)++[16]) ∧
    (paddedScan
      (aligned (1::1::11::5::6::6::6::9::Y) 1 1) 0 1
        (7+exitCarry
          (aligned (1::1::11::5::6::6::6::9::Y) 1 1).reverse 1) 4 =
      (10::6::5::4::5::6::6::12::R)++[10]) ∧
    exitCarry W.reverse 0=1 ∧ exitCarry Y.reverse 1=0 ∧
    W≠[] ∧ 9≤W.headD 0 ∧ W.headD 0≤15 ∧
    Y++[16]=phase38Scan (aligned W 0 0) 1
      (6+exitCarry (aligned W 0 0).reverse 0) ∧
    Terminal16State Y 7 ∧
    R++[10]=paddedScan (aligned Y 0 1) 1 1
      (8+exitCarry (aligned Y 0 1).reverse 1) 4 := by
  obtain ⟨hWr,h26tail,hState⟩ := phase26_fifteen_suffix W Y hW hN h26
  obtain ⟨hYr,h28tail⟩ := phase28_low_prefix_suffix Y R hY hK h28
  obtain ⟨hWne,hWlo,hWhi⟩ :=
    phase26_fifteen_suffix_head_bounds W Y hW hN hWr hYr h26tail
  exact ⟨h26,h28,hWr,hYr,hWne,hWlo,hWhi,h26tail,hState,h28tail⟩

#print axioms phase26_fifteen_aligned_prefix
#print axioms phase26_fifteen_scan_prefix
#print axioms phase26_fifteen_suffix
#print axioms phase28_low_aligned_prefix
#print axioms phase28_high_aligned_prefix
#print axioms phase28_low_prefix_suffix
#print axioms phase26_fifteen_suffix_head_bounds
#print axioms phase26_phase28_fifteen_complete_suffix
end PhaseTwentySixTwentyEightFifteenSevenSuffix
end UniformCapLeftTailDynamics
