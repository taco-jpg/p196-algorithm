import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneThirteenFifteenNineC9
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourFollowingNineEleven

/-! SAME actual C9 first following branch. All new constraints consume
the complete retained D491/C9 history and its actual residual maps.
SOURCE_ONLY_NOT_COMPILED. No whole C9 exclusion is claimed. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixtyOneThirteenFifteenNineC9 PhaseFiftyFourFollowingNineEleven
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseSixtyOneThirteenC9NineEleven

private theorem reverse_bit (W : List Nat) (c : Nat)
    (hW : bounded W) (hc : c≤1) : exitCarry W.reverse c≤1 :=
  exit_bound W.reverse c hc (fun x hx => hW x (List.mem_reverse.mp hx))

private theorem positive_head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hh : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil => simp only [List.headD_nil] at hh; omega
  | cons x X =>
    simp only [List.headD_cons] at hh
    simpa only [List.tail_cons,hh]

theorem c9_nine_following_forces_eleven
    (Q : Nat → List Nat) (C D E F K X R A B Z T U A1 B1 N P E1 D1 C1 : List Nat)
    (h : ThirteenFifteenNineC9Data Q C D E F K X R A B Z T U A1 B1 N P E1 D1 C1)
    (hNine : C1.headD 0=9) :
    T.headD 0=11 ∧ C1.tail.headD 0=14 ∧ D1.tail.headD 0=10 ∧
      E1.tail.headD 0=1 ∧ exitCarry D1.tail.tail.reverse 1=0 ∧
      exitCarry E1.tail.tail.reverse 1=0 := by
  have hRows : C1.headD 0=9 ∧ exitCarry C1.tail.reverse 1=1 ∧
      D1.headD 0=0 ∧ exitCarry D1.tail.reverse 0=1 ∧
      E1.headD 0=4 ∧ exitCarry E1.tail.reverse 1=0 := by
    rcases h.rows53_55_57_following with hn|ht
    · exact hn
    · omega
  let C2 := C1.tail
  let D2 := D1.tail
  let E2 := E1.tail
  have hCr : exitCarry C2.reverse 1=1 := hRows.2.1
  have hDHead : D1.headD 0=0 := hRows.2.2.1
  have hDr : exitCarry D2.reverse 0=1 := hRows.2.2.2.1
  have hEHead : E1.headD 0=4 := hRows.2.2.2.2.1
  have hEr : exitCarry E2.reverse 1=0 := hRows.2.2.2.2.2
  have hCW : C1=9::C2 := positive_head_word C1 9 (by decide) hNine
  have hEW : E1=4::E2 := positive_head_word E1 4 (by decide) hEHead
  have hDW : D1=0::D2 := by
    cases D1 with
    | nil =>
      have hBad : (0:Nat)=1 := by
        simpa only [D2,List.tail_nil,List.reverse_nil,exitCarry] using hDr
      omega
    | cons d D2a =>
      simp only [List.headD_cons] at hDHead
      simpa only [D2,List.tail_cons,hDHead]
  have hC2 : bounded C2 := fun x hx => h.bounded53_following x
    (by rw [hCW]; exact List.mem_cons_of_mem 9 hx)
  have hD2 : bounded D2 := fun x hx => h.earlier.bounded55_following x
    (by rw [hDW]; exact List.mem_cons_of_mem 0 hx)
  have hE2 : bounded E2 := fun x hx => h.earlier.earlier.bounded57_following x
    (by rw [hEW]; exact List.mem_cons_of_mem 4 hx)
  have hCImage : aligned C1 1 1=0::aligned C2 1 1 := by
    rw [hCW,aligned_cons,hCr] <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hDImage : aligned D1 0 0=1::aligned D2 0 0 := by
    rw [hDW,aligned_cons,hDr] <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hEImage : aligned E1 1 1=9::aligned E2 0 1 := by
    rw [hEW,aligned_cons,hEr] <;>
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hCI : bounded (aligned C2 1 1) := fun x hx => h.image53_following_bounded x
    (by rw [hCImage]; exact List.mem_cons_of_mem 0 hx)
  have hDI : bounded (aligned D2 0 0) := fun x hx => h.earlier.image55_following_bounded x
    (by rw [hDImage]; exact List.mem_cons_of_mem 1 hx)
  have hEI : bounded (aligned E2 0 1) := fun x hx => h.earlier.earlier.image57_following_bounded x
    (by rw [hEImage]; exact List.mem_cons_of_mem 9 hx)
  have hci := reverse_bit (aligned C2 1 1) 0 hCI (by decide)
  have hdi := reverse_bit (aligned D2 0 0) 0 hDI (by decide)
  have hei := reverse_bit (aligned E2 0 1) 1 hEI (by decide)
  have hCPort : exitCarry (aligned C1 1 1).reverse 0=0 := by
    rw [hCImage,List.reverse_cons,exit_append]
    change (0+exitCarry (aligned C2 1 1).reverse 0)/10=0
    omega
  have hDPort : exitCarry (aligned D1 0 0).reverse 0=0 := by
    rw [hDImage,List.reverse_cons,exit_append]
    change (1+exitCarry (aligned D2 0 0).reverse 0)/10=0
    omega
  have hEPort : exitCarry (aligned E1 1 1).reverse 1=
      exitCarry (aligned E2 0 1).reverse 1 := by
    rw [hEImage,List.reverse_cons,exit_append]
    change (9+exitCarry (aligned E2 0 1).reverse 1)/10=
      exitCarry (aligned E2 0 1).reverse 1
    omega
  have hCS : Terminal16State (C2++[10,13]) 7 :=
    terminal16_normal_step (C2++[10,13]) 2 9
      (by simpa only [hCW,List.cons_append] using h.state53_following)
      (by decide) (by decide)
  have hDS : Terminal16State (D2++[10]) 0 :=
    terminal16_normal_step (D2++[10]) 0 0
      (by simpa only [hDW,List.cons_append] using h.earlier.state55_following)
      (by decide) (by decide)
  have h54 : paddedScan (aligned C2 1 1) 0 0
      (exitCarry (aligned C2 1 1).reverse 0) 2=D2 := by
    have hh := h.residual54_following
    rw [hCPort,hCImage,padded_scan_cons,hDW] at hh
    have ht := (List.cons.inj hh).2
    have hm : exitCarry (aligned C2 1 1).reverse 0%10=
        exitCarry (aligned C2 1 1).reverse 0 := Nat.mod_eq_of_lt (by omega)
    simpa only [Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,hm] using ht
  have h56 : paddedScan (aligned D2 0 0) 0 0
      (1+exitCarry (aligned D2 0 0).reverse 0) 8=E2++[16] := by
    have hh := h.earlier.residual56_following
    rw [hDPort,hDImage,padded_scan_cons,hEW,List.cons_append] at hh
    have ht := (List.cons.inj hh).2
    have hm : (1+exitCarry (aligned D2 0 0).reverse 0)%10=
        1+exitCarry (aligned D2 0 0).reverse 0 := Nat.mod_eq_of_lt (by omega)
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hm] using ht
  have hEZero : exitCarry (aligned E2 0 1).reverse 1=0 := by
    have hh := congrArg (fun W : List Nat => W.headD 0)
      h.earlier.earlier.residual58_following
    rw [hEPort,hEImage,padded_scan_cons] at hh
    simp only [List.headD_cons,Nat.reduceAdd,Nat.reduceMod] at hh
    omega
  have h58 : paddedScan (aligned E2 0 1) 0 1 9 4=T++[10] := by
    have hh := h.earlier.earlier.residual58_following
    rw [hEPort,hEImage,padded_scan_cons] at hh
    have ht := (List.cons.inj hh).2
    simpa only [hEZero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using ht
  obtain ⟨hC14,hD10,hEOne,hDNext⟩ :=
    phase54_phase56_state_zero_positive_heads C2 D2 E2
      hC2 hD2 hE2 hCI hDI hCS hDS hCr hDr hEr h54 h56
  have hPositive := h.earlier.earlier.earlier
  obtain ⟨hTEleven,hENext⟩ := phase58_one_phase60_forces_eleven E2 T U
    hE2 hPositive.bounded59_following hEI hPositive.image59_following_bounded
    hEOne hPositive.reverse61_following h58 hPositive.residual60_following
  exact ⟨hTEleven,hC14,hD10,hEOne,hDNext,hENext⟩

#print axioms c9_nine_following_forces_eleven
end PhaseSixtyOneThirteenC9NineEleven
end UniformCapLeftTailDynamics
