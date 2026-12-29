import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightFifteenSevenSuffix

/-! Complementary complete phase26 cut for the SAME phase25 suffix after
10,13. The true forward inlet of the remaining aligned word is1.
The phase28 restriction is the existing shared low-prefix theorem.
No prefix census or physical reachability of a constructed word is used.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentySixTwentyEightFifteenSevenSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightTenThirteenSuffix

theorem phase26_ten_aligned_prefix
    (W : List Nat) (hW : bounded W) :
    aligned (5::9::10::11::10::11::10::13::W) 0 0 =
      11::9::1::4::2::4::2::(7+exitCarry W.reverse 0)::aligned W 1 0 := by
  have hr : exitCarry W.reverse 0≤1 := exit_bound W.reverse 0 (by decide)
    (fun a ha => hW a (List.mem_reverse.mp ha))
  have hq : (13+exitCarry W.reverse 0)/10=1 := by omega
  have hm : (13+exitCarry W.reverse 0)%10=3+exitCarry W.reverse 0 := by omega
  have ha : 4+(3+exitCarry W.reverse 0)=7+exitCarry W.reverse 0 := by omega
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,
    hq,hm,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,ha]

theorem phase26_ten_scan_prefix
    (N : List Nat) (r : Nat) (hN : bounded N) (hr : r≤1) :
    paddedScan (11::9::1::4::2::4::2::(7+r)::N) 0 0 0 8 =
      1::1::11::5::6::6::6::(9+r)::
        paddedScan N 0 0 (7+r+exitCarry N.reverse 0) 8 := by
  have hs : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun a ha => hN a (List.mem_reverse.mp ha))
  have hq : (7+r+exitCarry N.reverse 0)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hm : (7+r+exitCarry N.reverse 0)%10=7+r+exitCarry N.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hq0 : (7+r)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm0 : (7+r)%10=7+r := Nat.mod_eq_of_lt (by omega)
  have ha : (7+r)+2=9+r := by omega
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
    hq,hm,hq0,hm0,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,ha]

theorem phase26_ten_suffix
    (W Y : List Nat) (hW : bounded W)
    (hN : bounded (aligned W 1 0))
    (h26 : paddedScan
      (aligned (5::9::10::11::10::11::10::13::W) 0 0) 0 0 0 8 =
      (1::1::11::5::6::6::6::9::Y)++[16]) :
    exitCarry W.reverse 0=0 ∧
      Y++[16]=phase38Scan (aligned W 1 0) 0
        (7+exitCarry (aligned W 1 0).reverse 0) ∧
      Terminal16State Y 7 := by
  have hr : exitCarry W.reverse 0≤1 := exit_bound W.reverse 0 (by decide)
    (fun a ha => hW a (List.mem_reverse.mp ha))
  have he := h26
  rw [phase26_ten_aligned_prefix W hW,
    phase26_ten_scan_prefix (aligned W 1 0) _ hN hr] at he
  have hcell := congrArg
    (fun A : List Nat => A.tail.tail.tail.tail.tail.tail.tail.headD 0) he
  have hr0 : exitCarry W.reverse 0=0 := by
    simp only [List.cons_append,List.tail_cons,List.headD_cons] at hcell
    omega
  have htail := congrArg
    (fun A : List Nat => A.tail.tail.tail.tail.tail.tail.tail.tail) he
  have hmap : Y++[16]=phase38Scan (aligned W 1 0) 0
      (7+exitCarry (aligned W 1 0).reverse 0) := by
    change Y++[16]=paddedScan (aligned W 1 0) 0 0
      (7+exitCarry (aligned W 1 0).reverse 0) 8
    simpa only [List.cons_append,List.tail_cons,hr0,Nat.add_zero] using htail.symm
  exact ⟨hr0,hmap,aligned W 1 0,0,
    7+exitCarry (aligned W 1 0).reverse 0,hN,by decide,by omega,hmap⟩

theorem phase26_ten_suffix_head_sources
    (W Y : List Nat) (hW : bounded W)
    (hN : bounded (aligned W 1 0))
    (hWr : exitCarry W.reverse 0=0)
    (hYr : exitCarry Y.reverse 1=0)
    (hmap : Y++[16]=phase38Scan (aligned W 1 0) 0
      (7+exitCarry (aligned W 1 0).reverse 0)) :
    W≠[] ∧ (W.headD 0=0 ∨ W.headD 0=4 ∨ W.headD 0=5) := by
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
    have hh := congrArg (fun Z : List Nat => Z.headD 0) hmap
    have hh15 : (Y++[16]).headD 0=15 := by
      simpa only [phase38Scan,N152CarrySeparation.NeutralRunInverse.aligned,
        digits,exitCarry,List.reverse_nil,List.nil_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.headD_cons,Nat.reduceAdd] using hh
    omega
  | cons w A =>
    have hw : w≤18 := hW w List.mem_cons_self
    have hA : bounded A := fun a ha => hW a (List.mem_cons_of_mem w ha)
    let q := exitCarry A.reverse 0
    have hq : q≤1 := exit_bound A.reverse 0 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hquot : (w+q)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hWr
    have hw9 : w≤9 := by omega
    let a := (w+1)%10+(w+q)%10
    let N := aligned A ((w+1)/10) 0
    have hword : aligned (w::A) 1 0=a::N := by
      simp only [aligned_cons,a,N,q]
    have hNb : bounded N := by
      intro x hx
      apply hN x
      rw [hword]
      exact List.mem_cons_of_mem a hx
    let s := exitCarry N.reverse 0
    have hs : s≤1 := exit_bound N.reverse 0 (by decide)
      (fun x hx => hNb x (List.mem_reverse.mp hx))
    have hh := congrArg (fun Z : List Nat => Z.headD 0) hmap
    have hformula : (Y++[16]).headD 0=a%10+(7+(a+s)/10) := by
      change (Y++[16]).headD 0=
        (paddedScan (aligned (w::A) 1 0) 0 0
          (7+exitCarry (aligned (w::A) 1 0).reverse 0) 8).headD 0 at hh
      rw [hword] at hh
      simpa only [padded_scan_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,s,Nat.add_zero] using hh
    have hwCases : w=0 ∨ w=4 ∨ w=5 := by
      by_cases h9 : w=9
      · have hq0 : q=0 := by omega
        have ha9 : a=9 := by
          simp only [a,h9,hq0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod]
        rw [ha9] at hformula
        change (Y++[16]).headD 0=9+(7+(9+s)/10) at hformula
        omega
      · have hw8 : w≤8 := by omega
        have hm0 : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
        have hm1 : (w+q)%10=w+q := Nat.mod_eq_of_lt (by omega)
        have halin : a=2*w+1+q := by
          dsimp only [a]
          rw [hm0,hm1]
          omega
        have ha18 : a≤18 := by omega
        by_cases ha10 : a<10
        · have ham : a%10=a := Nat.mod_eq_of_lt ha10
          rw [ham] at hformula
          exact Or.inl (by omega)
        · have ha10' : 10≤a := by omega
          have ham : a%10=a-10 := by omega
          have haq : (a+s)/10=1 := by omega
          rw [ham,haq] at hformula
          exact Or.inr (by omega)
    exact ⟨by simp,by simpa only [List.headD_cons] using hwCases⟩

theorem phase26_phase28_ten_complete_suffix
    (W Y R : List Nat) (hW : bounded W) (hY : bounded Y)
    (hN : bounded (aligned W 1 0)) (hK : bounded (aligned Y 0 1))
    (h26 : paddedScan
      (aligned (5::9::10::11::10::11::10::13::W) 0 0) 0 0 0 8 =
      (1::1::11::5::6::6::6::9::Y)++[16])
    (h28 : paddedScan
      (aligned (1::1::11::5::6::6::6::9::Y) 1 1) 0 1
        (7+exitCarry
          (aligned (1::1::11::5::6::6::6::9::Y) 1 1).reverse 1) 4 =
      (10::6::5::4::5::6::6::12::R)++[10]) :
    (paddedScan
      (aligned (5::9::10::11::10::11::10::13::W) 0 0) 0 0 0 8 =
      (1::1::11::5::6::6::6::9::Y)++[16]) ∧
    (paddedScan
      (aligned (1::1::11::5::6::6::6::9::Y) 1 1) 0 1
        (7+exitCarry
          (aligned (1::1::11::5::6::6::6::9::Y) 1 1).reverse 1) 4 =
      (10::6::5::4::5::6::6::12::R)++[10]) ∧
    exitCarry W.reverse 0=0 ∧ exitCarry Y.reverse 1=0 ∧
    W≠[] ∧ (W.headD 0=0 ∨ W.headD 0=4 ∨ W.headD 0=5) ∧
    Y++[16]=phase38Scan (aligned W 1 0) 0
      (7+exitCarry (aligned W 1 0).reverse 0) ∧
    Terminal16State Y 7 ∧
    R++[10]=paddedScan (aligned Y 0 1) 1 1
      (8+exitCarry (aligned Y 0 1).reverse 1) 4 := by
  obtain ⟨hWr,h26tail,hState⟩ := phase26_ten_suffix W Y hW hN h26
  obtain ⟨hYr,h28tail⟩ := phase28_low_prefix_suffix Y R hY hK h28
  obtain ⟨hWne,hWh⟩ := phase26_ten_suffix_head_sources W Y hW hN hWr hYr h26tail
  exact ⟨h26,h28,hWr,hYr,hWne,hWh,h26tail,hState,h28tail⟩

#print axioms phase26_ten_aligned_prefix
#print axioms phase26_ten_scan_prefix
#print axioms phase26_ten_suffix
#print axioms phase26_ten_suffix_head_sources
#print axioms phase26_phase28_ten_complete_suffix
end PhaseTwentySixTwentyEightTenThirteenSuffix
end UniformCapLeftTailDynamics
