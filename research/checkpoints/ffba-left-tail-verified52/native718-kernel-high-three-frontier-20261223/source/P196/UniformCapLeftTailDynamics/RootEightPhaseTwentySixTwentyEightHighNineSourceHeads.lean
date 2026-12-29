import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighNineSuffix

/-! Source-head restrictions for the accepted high-nine late suffix.
The complete raw parent is retained. A separate finite word witness records
why these late constraints still require the earlier physical maps.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseTwentySixTwentyEightHighNineSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightHighNineSourceHeads

abbrev CompleteData (W Y R : List Nat) (z : Nat) : Prop :=
  (paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (7::12::12::9::7::7::3::z::W) 0 0) 0 0 0 8=(5::11::10::15::5::11::11::9::Y)++[16]) ∧ (paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::9::Y) 1 1) 0 1 (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::9::Y) 1 1).reverse 1) 4=(10::6::5::4::5::6::6::12::R)++[10]) ∧
    exitCarry Y.reverse 1=0 ∧ exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1).reverse 1=0 ∧
    Y≠[] ∧ (Y.headD 0≤4 ∨ Y.headD 0=9) ∧
    Terminal16State Y 3 ∧ R++[10]=paddedScan (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1) 0 1 9 4 ∧ ((z=1 ∧ exitCarry W.reverse 0=1 ∧ Y++[16]=phase38Scan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0 (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0)) ∨ (z=6 ∧ exitCarry W.reverse 0=0 ∧ Y++[16]=phase38Scan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1 (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0)))
abbrev SourceRows (W : List Nat) (z : Nat) : Prop :=
  W≠[] ∧
    ((z=1 ∧ (W.headD 0=10 ∨ W.headD 0=13 ∨ W.headD 0=15 ∨ W.headD 0=17)) ∨
     (z=6 ∧ (W.headD 0=0 ∨ W.headD 0=3 ∨ W.headD 0=4 ∨ W.headD 0=5 ∨ W.headD 0=7)))

private theorem one_cell_sources (w c d n y : Nat)
    (hw : w≤18) (hc : c≤1) (hd : d≤1)
    (hn : n=w%10+(w+c)%10) (hr : (w+c)/10=1)
    (hy : y=n%10+(3+(n+d)/10)) (hyRows : y≤4 ∨ y=9) :
    w=10 ∨ w=13 ∨ w=15 ∨ w=17 := by
  have hcCases : c=0 ∨ c=1 := by omega
  have hdCases : d=0 ∨ d=1 := by omega
  have hwCases : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 ∨ w=10 ∨ w=11 ∨ w=12 ∨ w=13 ∨ w=14 ∨ w=15 ∨ w=16 ∨ w=17 ∨ w=18 := by omega
  subst n
  subst y
  rcases hcCases with rfl | rfl <;>
    rcases hdCases with rfl | rfl <;>
    rcases hwCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod] <;>
    first | decide +kernel | omega

private theorem six_cell_sources (w c d n y : Nat)
    (hw : w≤18) (hc : c≤1) (hd : d≤1)
    (hn : n=w%10+(w+c)%10) (hr : (w+c)/10=0)
    (hy : y=(n+1)%10+(2+(n+d)/10)) (hyRows : y≤4 ∨ y=9) :
    w=0 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=7 := by
  have hcCases : c=0 ∨ c=1 := by omega
  have hdCases : d=0 ∨ d=1 := by omega
  have hwCases : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 ∨ w=10 ∨ w=11 ∨ w=12 ∨ w=13 ∨ w=14 ∨ w=15 ∨ w=16 ∨ w=17 ∨ w=18 := by omega
  subst n
  subst y
  rcases hcCases with rfl | rfl <;>
    rcases hdCases with rfl | rfl <;>
    rcases hwCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod] <;>
    first | decide +kernel | omega

theorem source_rows_from_complete_cut
    (W Y : List Nat) (z : Nat)
    (hW : bounded W) (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 0))
    (hYne : Y≠[]) (hYrows : Y.headD 0≤4 ∨ Y.headD 0=9)
    (hRows : ((z=1 ∧ exitCarry W.reverse 0=1 ∧ Y++[16]=phase38Scan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0 (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0)) ∨ (z=6 ∧ exitCarry W.reverse 0=0 ∧ Y++[16]=phase38Scan (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1 (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0)))) :
    SourceRows W z := by
  cases W with
  | nil =>
    rcases hRows with hOne | hSix
    · have hb : (0 : Nat)=1 := by
        simpa only [List.reverse_nil,exitCarry] using hOne.2.1
      omega
    · have hm := hSix.2.2
      change Y++[16]=[11] at hm
      have hl := congrArg List.length hm
      simp only [List.length_append,List.length_cons,List.length_nil] at hl
      have hnil : Y=[] := List.length_eq_zero_iff.mp (by omega)
      exact False.elim (hYne hnil)
  | cons w C =>
    have hw : w≤18 := hW w List.mem_cons_self
    have hC : bounded C := fun a ha => hW a (List.mem_cons_of_mem w ha)
    let c := exitCarry C.reverse 0
    have hc : c≤1 := exit_bound C.reverse 0 (by decide)
      (fun a ha => hC a (List.mem_reverse.mp ha))
    let n := w%10+(w+c)%10
    let M := N152CarrySeparation.NeutralRunInverse.aligned C (w/10) 0
    have hshape : N152CarrySeparation.NeutralRunInverse.aligned (w::C) 0 0=n::M := by
      simpa only [Nat.add_zero,n,c,M] using (N152CarrySeparation.NeutralRunInverse.aligned_cons w C 0 0)
    have hM : bounded M := by
      intro a ha
      apply hN a
      rw [hshape]
      exact List.mem_cons_of_mem n ha
    let d := exitCarry M.reverse 0
    have hd : d≤1 := exit_bound M.reverse 0 (by decide)
      (fun a ha => hM a (List.mem_reverse.mp ha))
    have hYhead : (Y++[16]).headD 0=Y.headD 0 := by
      cases Y with
      | nil => exact False.elim (hYne rfl)
      | cons y L => rfl
    refine ⟨by simp,?_⟩
    rcases hRows with ⟨hz,hwr,hm⟩ | ⟨hz,hwr,hm⟩
    · have hr : (w+c)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,c] using hwr
      change Y++[16]=paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (w::C) 0 0) 0 0
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (w::C) 0 0).reverse 0) 8 at hm
      have hh := congrArg (fun L : List Nat => L.headD 0) hm
      dsimp only at hh
      rw [hYhead] at hh
      simp only [hshape,padded_scan_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,Nat.add_zero] at hh
      have hy : Y.headD 0=n%10+(3+(n+d)/10) := hh
      have hs := one_cell_sources w c d n (Y.headD 0) hw hc hd rfl hr hy hYrows
      exact Or.inl ⟨hz,by simpa only [List.headD_cons] using hs⟩
    · have hr : (w+c)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,c] using hwr
      change Y++[16]=paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (w::C) 0 0) 1 0
        (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (w::C) 0 0).reverse 0) 8 at hm
      have hh := congrArg (fun L : List Nat => L.headD 0) hm
      dsimp only at hh
      rw [hYhead] at hh
      simp only [hshape,padded_scan_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry] at hh
      have hy : Y.headD 0=(n+1)%10+(2+(n+d)/10) := hh
      have hs := six_cell_sources w c d n (Y.headD 0) hw hc hd rfl hr hy hYrows
      exact Or.inr ⟨hz,by simpa only [List.headD_cons] using hs⟩

theorem phase26_phase28_high_nine_source_heads
    (W Y R : List Nat) (z : Nat) (hz : z=1 ∨ z=6)
    (hW : bounded W) (hY : bounded Y)
    (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned W 0 0)) (hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 1 1))
    (h26 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (7::12::12::9::7::7::3::z::W) 0 0) 0 0 0 8=(5::11::10::15::5::11::11::9::Y)++[16]) (h28 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::9::Y) 1 1) 0 1 (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::5::11::11::9::Y) 1 1).reverse 1) 4=(10::6::5::4::5::6::6::12::R)++[10]) :
    CompleteData W Y R z ∧ SourceRows W z := by
  have hAll : CompleteData W Y R z :=
    phase26_phase28_high_one_six_complete_suffix W Y R z hz hW hY hN hK h26 h28
  have hCopy := hAll
  rcases hCopy with ⟨_,_,_,_,hNe,hHeads,_,_,hRows⟩
  exact ⟨hAll,source_rows_from_complete_cut W Y z hW hN hNe hHeads hRows⟩

theorem abstract_late_word_witness :
    let W : List Nat := [10,6,4]
    let Y : List Nat := [3,4,12]
    let R : List Nat := [16,16,14]
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned ([7,12,12,9,7,7,3,1]++W) 0 0) 0 0 0 8=
      ([5,11,10,15,5,11,11,9]++Y)++[16] ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned ([5,11,10,15,5,11,11,9]++Y) 1 1) 0 1
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned ([5,11,10,15,5,11,11,9]++Y) 1 1).reverse 1) 4=
      ([10,6,5,4,5,6,6,12]++R)++[10] := by
  decide +kernel

#print axioms one_cell_sources
#print axioms six_cell_sources
#print axioms source_rows_from_complete_cut
#print axioms phase26_phase28_high_nine_source_heads
#print axioms abstract_late_word_witness
end PhaseTwentySixTwentyEightHighNineSourceHeads
end UniformCapLeftTailDynamics
