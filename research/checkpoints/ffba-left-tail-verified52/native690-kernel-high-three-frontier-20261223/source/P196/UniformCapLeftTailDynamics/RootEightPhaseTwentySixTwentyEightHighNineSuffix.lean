import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! Complete late suffix constraints for the high-nine phase27 prefix.
All cuts retain the same complete words and true reflected carries.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightHighNineSuffix

theorem phase28_high_nine_suffix
    (Y R : List Nat) (hY : bounded Y) (hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1))
    (h28 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::9::Y) 1 1) 0 1 (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::9::Y) 1 1).reverse 1) 4=(10::6::5::4::5::6::6::12::R)++[10]) :
    exitCarry Y.reverse 1=0 ∧ exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1).reverse 1=0 ∧
      R++[10]=paddedScan (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1) 0 1 9 4 := by
  have hrb := exit_bound Y.reverse 1 (by decide)
    (fun a ha => hY a (List.mem_reverse.mp ha))
  have hsb := exit_bound (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1).reverse 1 (by decide)
    (fun a ha => hK a (List.mem_reverse.mp ha))
  have hr : exitCarry Y.reverse 1=0 ∨ exitCarry Y.reverse 1=1 := by omega
  have hs : exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1).reverse 1=0 ∨ exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1).reverse 1=1 := by omega
  rcases hr with hr0 | hr1
  · rcases hs with hs0 | hs1
    · have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h28
      have hm : R++[10]=paddedScan (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1) 0 1 9 4 := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons, padded_scan_cons, List.reverse_cons, exit_append, exitCarry, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, List.cons_append, List.nil_append, List.tail_cons, List.headD_cons, hr0, hs0] using ht.symm
      exact ⟨hr0,hs0,hm⟩
    · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h28
      have hb : (13 : Nat)=12 := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons, padded_scan_cons, List.reverse_cons, exit_append, exitCarry, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, List.cons_append, List.nil_append, List.tail_cons, List.headD_cons, hr0, hs1] using hc
      omega
  · rcases hs with hs0 | hs1
    · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.headD 0) h28
      have hb : (7 : Nat)=6 := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons, padded_scan_cons, List.reverse_cons, exit_append, exitCarry, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, List.cons_append, List.nil_append, List.tail_cons, List.headD_cons, hr1, hs0] using hc
      omega
    · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.headD 0) h28
      have hb : (7 : Nat)=6 := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons, padded_scan_cons, List.reverse_cons, exit_append, exitCarry, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, List.cons_append, List.nil_append, List.tail_cons, List.headD_cons, hr1, hs1] using hc
      omega

theorem aligned_one_low_reverse_head_rows
    (Y : List Nat) (hYr : exitCarry Y.reverse 1=0)
    (hKr : exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1).reverse 1=0) :
    Y≠[] ∧ (Y.headD 0≤4 ∨ Y.headD 0=9) := by
  cases Y with
  | nil =>
    have hb : (1 : Nat)=0 := by simpa only [List.reverse_nil,exitCarry] using hYr
    omega
  | cons y C =>
    have hyq : (y+exitCarry C.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hYr
    have hy : y≤9 := by omega
    have hword := N152CarrySeparation.NeutralRunInverse.aligned_cons y C 1 1
    rw [hword] at hKr
    have hgq : ((y+1)%10+(y+exitCarry C.reverse 1)%10+
        exitCarry (N152CarrySeparation.NeutralRunInverse.aligned C ((y+1)/10) 1).reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hKr
    have hg : (y+1)%10+(y+exitCarry C.reverse 1)%10≤9 := by omega
    refine ⟨by simp,?_⟩
    by_cases h9 : y=9
    · exact Or.inr (by simpa only [List.headD_cons] using h9)
    · have hm : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
      have hn : (y+exitCarry C.reverse 1)%10=y+exitCarry C.reverse 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm,hn] at hg
      exact Or.inl (by simpa only [List.headD_cons] using (show y≤4 by omega))

theorem phase26_high_one_six_suffix
    (W Y : List Nat) (z : Nat) (hz : z=1 ∨ z=6)
    (hW : bounded W) (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 0))
    (h26 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (7::12::12::9::7::7::3::z::W) 0 0) 0 0 0 8=(5::11::10::15::5::11::11::9::Y)++[16]) :
    (paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (7::12::12::9::7::7::3::z::W) 0 0) 0 0 0 8=(5::11::10::15::5::11::11::9::Y)++[16]) ∧ (((z=1 ∧ exitCarry W.reverse 0=1 ∧ Y++[16]=phase38Scan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0 (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0)) ∨ (z=6 ∧ exitCarry W.reverse 0=0 ∧ Y++[16]=phase38Scan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1 (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0))) ∧ Terminal16State Y 3) := by
  refine ⟨h26,?_⟩
  have hrb := exit_bound W.reverse 0 (by decide)
    (fun a ha => hW a (List.mem_reverse.mp ha))
  have hsb := exit_bound (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0 (by decide)
    (fun a ha => hN a (List.mem_reverse.mp ha))
  have hr : exitCarry W.reverse 0=0 ∨ exitCarry W.reverse 0=1 := by omega
  have hs : exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0=0 ∨ exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0=1 := by omega
  rcases hz with rfl | rfl
  · rcases hr with hr0 | hr1
    · rcases hs with hs0 | hs1
      · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h26
        have hb : (8 : Nat)=9 := by
          simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons, padded_scan_cons, List.reverse_cons, exit_append, exitCarry, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, List.cons_append, List.nil_append, List.tail_cons, List.headD_cons, hr0, hs0] using hc
        omega
      · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h26
        have hb : (8 : Nat)=9 := by
          simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons, padded_scan_cons, List.reverse_cons, exit_append, exitCarry, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, List.cons_append, List.nil_append, List.tail_cons, List.headD_cons, hr0, hs1] using hc
        omega
    · rcases hs with hs0 | hs1
      · have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h26
        have hm : Y++[16]=paddedScan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0 0 (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) 8 := by
          simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons, padded_scan_cons, List.reverse_cons, exit_append, exitCarry, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, List.cons_append, List.nil_append, List.tail_cons, List.headD_cons, hr1, hs0] using ht.symm
        have hm' : Y++[16]=phase38Scan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0 (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) := hm
        refine ⟨Or.inl ⟨rfl,hr1,hm'⟩,?_⟩
        exact ⟨N152CarrySeparation.NeutralRunInverse.aligned W 0 0,0,3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0,hN,by decide,by omega,hm'⟩
      · have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h26
        have hm : Y++[16]=paddedScan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0 0 (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) 8 := by
          simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons, padded_scan_cons, List.reverse_cons, exit_append, exitCarry, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, List.cons_append, List.nil_append, List.tail_cons, List.headD_cons, hr1, hs1] using ht.symm
        have hm' : Y++[16]=phase38Scan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0 (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) := hm
        refine ⟨Or.inl ⟨rfl,hr1,hm'⟩,?_⟩
        exact ⟨N152CarrySeparation.NeutralRunInverse.aligned W 0 0,0,3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0,hN,by decide,by omega,hm'⟩
  · rcases hr with hr0 | hr1
    · rcases hs with hs0 | hs1
      · have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h26
        have hm : Y++[16]=paddedScan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1 0 (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) 8 := by
          simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons, padded_scan_cons, List.reverse_cons, exit_append, exitCarry, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, List.cons_append, List.nil_append, List.tail_cons, List.headD_cons, hr0, hs0] using ht.symm
        have hm' : Y++[16]=phase38Scan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1 (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) := hm
        refine ⟨Or.inr ⟨rfl,hr0,hm'⟩,?_⟩
        exact ⟨N152CarrySeparation.NeutralRunInverse.aligned W 0 0,1,2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0,hN,by decide,by omega,hm'⟩
      · have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h26
        have hm : Y++[16]=paddedScan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1 0 (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) 8 := by
          simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons, padded_scan_cons, List.reverse_cons, exit_append, exitCarry, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, List.cons_append, List.nil_append, List.tail_cons, List.headD_cons, hr0, hs1] using ht.symm
        have hm' : Y++[16]=phase38Scan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1 (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) := hm
        refine ⟨Or.inr ⟨rfl,hr0,hm'⟩,?_⟩
        exact ⟨N152CarrySeparation.NeutralRunInverse.aligned W 0 0,1,2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0,hN,by decide,by omega,hm'⟩
    · rcases hs with hs0 | hs1
      · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h26
        have hb : (10 : Nat)=9 := by
          simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons, padded_scan_cons, List.reverse_cons, exit_append, exitCarry, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, List.cons_append, List.nil_append, List.tail_cons, List.headD_cons, hr1, hs0] using hc
        omega
      · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h26
        have hb : (10 : Nat)=9 := by
          simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons, padded_scan_cons, List.reverse_cons, exit_append, exitCarry, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, List.cons_append, List.nil_append, List.tail_cons, List.headD_cons, hr1, hs1] using hc
        omega

theorem phase26_phase28_high_one_six_complete_suffix
    (W Y R : List Nat) (z : Nat) (hz : z=1 ∨ z=6)
    (hW : bounded W) (hY : bounded Y)
    (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 0)) (hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1))
    (h26 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (7::12::12::9::7::7::3::z::W) 0 0) 0 0 0 8=(5::11::10::15::5::11::11::9::Y)++[16]) (h28 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::9::Y) 1 1) 0 1 (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::9::Y) 1 1).reverse 1) 4=(10::6::5::4::5::6::6::12::R)++[10]) :
    (paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (7::12::12::9::7::7::3::z::W) 0 0) 0 0 0 8=(5::11::10::15::5::11::11::9::Y)++[16]) ∧ (paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::9::Y) 1 1) 0 1 (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::9::Y) 1 1).reverse 1) 4=(10::6::5::4::5::6::6::12::R)++[10]) ∧
    exitCarry Y.reverse 1=0 ∧ exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1).reverse 1=0 ∧
    Y≠[] ∧ (Y.headD 0≤4 ∨ Y.headD 0=9) ∧
    Terminal16State Y 3 ∧ R++[10]=paddedScan (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1) 0 1 9 4 ∧ ((z=1 ∧ exitCarry W.reverse 0=1 ∧ Y++[16]=phase38Scan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0 (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0)) ∨ (z=6 ∧ exitCarry W.reverse 0=0 ∧ Y++[16]=phase38Scan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1 (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0))) := by
  obtain ⟨_,hRows,hState⟩ := phase26_high_one_six_suffix W Y z hz hW hN h26
  obtain ⟨hYr,hKr,hTail⟩ := phase28_high_nine_suffix Y R hY hK h28
  obtain ⟨hNe,hHeads⟩ := aligned_one_low_reverse_head_rows Y hYr hKr
  exact ⟨h26,h28,hYr,hKr,hNe,hHeads,hState,hTail,hRows⟩

#print axioms phase28_high_nine_suffix
#print axioms aligned_one_low_reverse_head_rows
#print axioms phase26_high_one_six_suffix
#print axioms phase26_phase28_high_one_six_complete_suffix
end PhaseTwentySixTwentyEightHighNineSuffix
end UniformCapLeftTailDynamics
