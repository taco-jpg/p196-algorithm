import P196.UniformCapLeftTailDynamics.RootEightFifthOneLowLate
import P196.UniformCapLeftTailDynamics.RootEightPhaseNineFiveZeroPins
import P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
import Lean.PrivateName

/-! A coupled phase-eight through phase-eleven consequence for the same
actual return. The small fifth-cell alternative will be supplied by the
complete moving prefix, not by an independently chosen inlet. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open OpeningSixthContinuationInternal FifthOneLowPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000


macro "existingMovingShiftedLast" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
    `UniformCapLeftTailDynamics.shifted_last))

macro "existingMovingAlignedLast" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
    `UniformCapLeftTailDynamics.aligned_last))

macro "existingMovingDropBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightClosingSixDoubleHighEighth
    `UniformCapLeftTailDynamics.drop_bound))

private theorem moving_low_last_arithmetic
    (x c n : Nat) (hx : x≤11) (hc : c≤1)
    (he : (x+c)/10=1) (hn : n=(x+c)%10+x%10) :
    (n≤3 ∨ n=9) ∧ (n=3 → x=11 ∧ c=1) := by
  omega

private theorem moving_low_terminal
    (T L : List Nat) (hT : bounded T) (hTne : T≠[])
    (hL : bounded L) (hLne : L≠[])
    (hE : phaseSixPrefix T 11=8::L)
    (hcarry : exitCarry L 0=1) :
    ((aligned L 0 0).getLastD 0≤3 ∨ (aligned L 0 0).getLastD 0=9) ∧
    ((aligned L 0 0).getLastD 0=3 →
      L.getLastD 0=11 ∧ exitCarry L.dropLast 0=1) := by
  have hTc : exitCarry T 0≤1 := exit_bound T 0 (by decide) hT
  have hlast := existingMovingShiftedLast T 0 1
    ((11+exitCarry T 0)%10) (1+exitCarry T.reverse 1) hTne
  change (phaseSixPrefix T 11).getLastD 0=
    (11+exitCarry T 0)%10+(T.getLastD 0+1)%10 at hlast
  have hcat : (8::L)=(8::L.dropLast)++[L.getLastD 0] :=
    congrArg (List.cons 8) (opening_split_last L hLne)
  rw [hE,hcat,List.getLastD_concat] at hlast
  have hdigit : (T.getLastD 0+1)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hLlast : L.getLastD 0≤11 := by omega
  have hdrop : bounded L.dropLast := existingMovingDropBound L hL hLne
  have hc : exitCarry L.dropLast 0≤1 :=
    exit_bound L.dropLast 0 (by decide) hdrop
  have he : (L.getLastD 0+exitCarry L.dropLast 0)/10=1 := by
    rw [opening_split_last L hLne,exit_append] at hcarry
    exact hcarry
  have ha := existingMovingAlignedLast L 0 0 hLne
  simp only [Nat.add_zero] at ha
  exact moving_low_last_arithmetic (L.getLastD 0) (exitCarry L.dropLast 0)
    ((aligned L 0 0).getLastD 0) hLlast hc he ha

theorem returning_phase8_fifth_small_phase11_pins
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length)
    (hv8 : tail3 (Q 8)=5) (hw8 : tail2 (Q 8)=0)
    (hz8 : tail1 (Q 8)=4) (hx8 : tail0 (Q 8)=8)
    (hn8 : tail4 (Q 8)≤3 ∨ tail4 (Q 8)=9) :
    tail4 (Q 8)=3 ∧ tail3 (Q 9)=8 ∧ fourthInlet Q 9=1 ∧
      tail3 (Q 10)=17 ∧ tail2 (Q 11)=9 ∧ thirdInlet Q 11=1 := by
  obtain ⟨_,hw9,hz9,hx9,hk9,ha9,_⟩ :=
    returning_phase8_four_five_zero_late Q h hw 1 (by decide)
      (by simpa only [Nat.reduceAdd] using hv8) hw8 hz8 hx8
  obtain ⟨hw10,hz10,_,_,ha11⟩ :=
    returning_phase9_five_zero_outlet11_one Q h hw hw9 hz9 hx9 hk9
  have hwidth (t : Nat) (ht : t<228) : 5≤(Q t).length := by
    rw [returning_left_constant_width 0 Q h t ht]
    exact hw
  have hp39 := prefix3_exit (Q 9)
    (by have := hwidth 9 (by decide); omega) (tableFrame 9).lowIn
  change thirdInlet Q 9=(tail3 (Q 9)+fourthInlet Q 9)/10 at hp39
  have hcarry9 : (tail3 (Q 9)+fourthInlet Q 9)/10=0 := by
    rw [←hp39,hk9]
  have h8 := returning_four_tail 0 Q h hw 8 (by decide)
  change FourTailStep true false 8 (tail4 (Q 8)) (tail3 (Q 8))
    (tail2 (Q 8)) (tail1 (Q 8)) (tail0 (Q 8))
    (exitCarry (prefix5 (Q 8)) (tableFrame 8).lowIn)
    (tail3 (Q 9)) (tail2 (Q 9)) (tail1 (Q 9)) (tail0 (Q 9)) at h8
  rw [hv8,hw8,hz8,hx8] at h8
  dsimp only [FourTailStep] at h8
  rcases h8 with ⟨_,he8,_,_,hV9⟩
  change tail3 (Q 9)=
    (5+(tail4 (Q 8)+exitCarry (prefix5 (Q 8)) (tableFrame 8).lowIn)/10)%10+
    tail4 (Q 8)%10 at hV9
  have hn89 : tail4 (Q 8)≤9 := by omega
  have hb8 : (tail4 (Q 8)+exitCarry (prefix5 (Q 8)) (tableFrame 8).lowIn)/10≤1 := by omega
  have hr5 : (5+(tail4 (Q 8)+exitCarry (prefix5 (Q 8)) (tableFrame 8).lowIn)/10)%10 =
      5+(tail4 (Q 8)+exitCarry (prefix5 (Q 8)) (tableFrame 8).lowIn)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have hrn : tail4 (Q 8)%10=tail4 (Q 8) := Nat.mod_eq_of_lt (by omega)
  rw [hr5,hrn] at hV9
  have hn83 : tail4 (Q 8)≤3 := by omega
  have hzero8 : (tail4 (Q 8)+exitCarry (prefix5 (Q 8)) (tableFrame 8).lowIn)/10=0 := by omega
  rw [hzero8,Nat.add_zero] at hV9
  have hv9lo : 5≤tail3 (Q 9) := by omega
  have hv9hi : tail3 (Q 9)≤8 := by omega
  have hp49 := prefix4_exit (Q 9) (hwidth 9 (by decide)) (tableFrame 9).lowIn
  change fourthInlet Q 9=(tail4 (Q 9)+
    exitCarry (prefix5 (Q 9)) (tableFrame 9).lowIn)/10 at hp49
  have h9 := returning_four_tail 0 Q h hw 9 (by decide)
  change FourTailStep false false 16 (tail4 (Q 9)) (tail3 (Q 9))
    (tail2 (Q 9)) (tail1 (Q 9)) (tail0 (Q 9))
    (exitCarry (prefix5 (Q 9)) (tableFrame 9).lowIn)
    (tail3 (Q 10)) (tail2 (Q 10)) (tail1 (Q 10)) (tail0 (Q 10)) at h9
  rw [hw9,hz9,hx9] at h9
  dsimp only [FourTailStep] at h9
  rw [←hp49] at h9
  rcases h9 with ⟨_,_,_,hthree9,hV10⟩
  change tail3 (Q 10)=(tail3 (Q 9)+fourthInlet Q 9)%10+
    tail3 (Q 9)%10 at hV10
  dsimp only [ThreeTailStep] at hthree9
  rw [←hp39,hk9] at hthree9
  rcases hthree9 with ⟨_,hq9,_,hpair9,_⟩
  have hr9 : (tail3 (Q 9)+fourthInlet Q 9)%10 =
      tail3 (Q 9)+fourthInlet Q 9 := Nat.mod_eq_of_lt (by omega)
  have hr90 : tail3 (Q 9)%10=tail3 (Q 9) := Nat.mod_eq_of_lt (by omega)
  rw [hr9,hr90] at hV10
  have hv10lo : 10≤tail3 (Q 10) := by omega
  have hv10hi : tail3 (Q 10)≤17 := by omega
  dsimp only [TwoTailStep] at hpair9
  rcases hpair9 with ⟨_,_,_,_,_,_,_,_,hX10,_⟩
  have hx10 := hX10 rfl
  change tail0 (Q 10)=5 at hx10
  have h10 := returning_three_tail 0 Q h hw 10 (by decide)
  change ThreeTailStep true false 14 (tail3 (Q 10)) (tail2 (Q 10))
    (tail1 (Q 10)) (tail0 (Q 10)) (fourthInlet Q 10)
    (tail2 (Q 11)) (tail1 (Q 11)) (tail0 (Q 11)) at h10
  rw [hw10,hz10,hx10] at h10
  dsimp only [ThreeTailStep] at h10
  rcases h10 with ⟨_,hq10,_,_,hW11⟩
  change tail2 (Q 11)=(10+(tail3 (Q 10)+fourthInlet Q 10)/10)%10+
    (tail3 (Q 10)+1)%10 at hW11
  have hcarry10 : (tail3 (Q 10)+fourthInlet Q 10)/10=1 := by omega
  rw [hcarry10] at hW11
  change tail2 (Q 11)=1+(tail3 (Q 10)+1)%10 at hW11
  have h11 := returning_left_two_tail 0 Q h (by omega) 11 (by decide)
  change TwoTailStep false false 10 (tail1 (Q 11)) (tail0 (Q 11))
    (tail2 (Q 11)) (thirdInlet Q 11)
    (tail1 (Q 12)) (tail0 (Q 12)) at h11
  dsimp only [TwoTailStep] at h11
  have hk11 := h11.2.2.2.2.1
  change (tail2 (Q 11)+thirdInlet Q 11)/10=1 at ha11
  have hv1017 : tail3 (Q 10)=17 := by omega
  have hw119 : tail2 (Q 11)=9 := by rw [hv1017] at hW11; exact hW11
  have hk111 : thirdInlet Q 11=1 := by omega
  have hv98 : tail3 (Q 9)=8 := by omega
  have hq91 : fourthInlet Q 9=1 := by omega
  have hn83eq : tail4 (Q 8)=3 := by omega
  exact ⟨hn83eq,hv98,hq91,hv1017,hw119,hk111⟩


theorem returning_left_root_eight_fifth_one_low_phase11_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (p : Nat)
    (hroot : Q 0=P++[p,17,1,0,8,6,2])
    (hlow4 : tail3 (Q 4)=5) :
    (p=2 ∨ p=11) ∧ LowCarryOneTrace Q ∧ LowLateTrace Q ∧
    ∃ L : List Nat, prefix3 (Q 7)=8::L ∧
      L.getLastD 0=11 ∧ exitCarry L.dropLast 0=1 ∧
      tail4 (Q 8)=3 ∧ tail3 (Q 9)=8 ∧ fourthInlet Q 9=1 ∧
      tail3 (Q 10)=17 ∧ tail2 (Q 11)=9 ∧ thirdInlet Q 11=1 := by
  obtain ⟨hp,hcarry,hlate⟩ :=
    returning_left_root_eight_fifth_one_low_late Q h P p hroot hlow4
  have ht := hlate
  dsimp only [LowLateTrace] at ht
  rcases ht with ⟨L,hpref7,hL,hLc,_,hrow7,hrow8,_,_,_,_,_,_⟩
  have hLne : L≠[] := by
    intro he
    simp [he,exitCarry] at hLc
  let T := aligned (phaseFourPrefix (prefix5 (Q 4))) 1 1
  have hc := hcarry
  dsimp only [LowCarryOneTrace] at hc
  rcases hc with ⟨_,_,_,_,hrow6⟩
  change Q 6=T++[11,0,0,2] at hrow6
  have hwidth : 7≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hw6 : 7≤(Q 6).length := by
    rw [returning_left_constant_width 0 Q h 6 (by decide)]
    exact hwidth
  have hTne : T≠[] := by
    intro he
    rw [hrow6,he] at hw6
    simp at hw6
  have h6 := h 6 (by decide)
  change Accept (leftFrame (tableFrame 6) 0 2 4)
    (Q 6++[2,2]) (Q 7++[4,4]) at h6
  rw [hrow6] at h6
  have hT : bounded T := by
    intro x hx
    exact h6.1 x (List.mem_append_left _ (List.mem_append_left _ hx))
  have hTc : exitCarry T 0≤1 := exit_bound T 0 (by decide) hT
  have hraw := phase6_zero_zero_prefix T (Q 7) 11
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h6)
  have hz : (11+exitCarry T 0)/10+11%10=2 := by omega
  rw [hz] at hraw
  have hE : phaseSixPrefix T 11=8::L :=
    List.append_cancel_right (hraw.symm.trans hrow7)
  have hterminal := moving_low_terminal T L hT hTne hL hLne hE hLc
  have hpref8 : prefix4 (Q 8)=aligned L 0 0 := by
    rw [hrow8]
    simp only [prefix4,prefix3,List.dropLast_append_cons,
      List.dropLast_cons₂,List.dropLast_single,List.append_nil]
  have hn8 : tail4 (Q 8)=(aligned L 0 0).getLastD 0 := by
    dsimp only [tail4]
    rw [hpref8]
  have hcat8 : Q 8=(aligned L 0 0++[5])++[0,4,8] :=
    hrow8.trans (List.append_assoc (aligned L 0 0) [5] [0,4,8]).symm
  have htails : prefix3 (Q 8)=aligned L 0 0++[5] ∧
      tail2 (Q 8)=0 ∧ tail1 (Q 8)=4 ∧ tail0 (Q 8)=8 := by
    rw [hcat8]
    exact opening_append_tails (aligned L 0 0++[5]) 0 4 8
  have hv8 : tail3 (Q 8)=5 := by
    dsimp only [tail3]
    rw [htails.1,List.getLastD_concat]
  have hnmask : tail4 (Q 8)≤3 ∨ tail4 (Q 8)=9 := by
    rw [hn8]
    exact hterminal.1
  obtain ⟨hn3,hv9,hq9,hv10,hw11,hk11⟩ :=
    returning_phase8_fifth_small_phase11_pins Q h (by omega)
      hv8 htails.2.1 htails.2.2.1 htails.2.2.2 hnmask
  obtain ⟨hL11,hLc1⟩ := hterminal.2 (by rw [←hn8]; exact hn3)
  exact ⟨hp,hcarry,hlate,L,hpref7,hL11,hLc1,hn3,hv9,hq9,hv10,hw11,hk11⟩

theorem checked_left_root_eight_fifth_one_low_phase11_prefix
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (p : Nat)
    (hroot : rowFn rows 0=P++[p,17,1,0,8,6,2])
    (hlow4 : tail3 (rowFn rows 4)=5) :
    (p=2 ∨ p=11) ∧ LowCarryOneTrace (rowFn rows) ∧ LowLateTrace (rowFn rows) ∧
    ∃ L : List Nat, prefix3 (rowFn rows 7)=8::L ∧
      L.getLastD 0=11 ∧ exitCarry L.dropLast 0=1 ∧
      tail4 (rowFn rows 8)=3 ∧ tail3 (rowFn rows 9)=8 ∧ fourthInlet (rowFn rows) 9=1 ∧
      tail3 (rowFn rows 10)=17 ∧ tail2 (rowFn rows 11)=9 ∧ thirdInlet (rowFn rows) 11=1 :=
  returning_left_root_eight_fifth_one_low_phase11_prefix (rowFn rows)
    (returning_left_of_checked 0 rows h) P p hroot hlow4

#print axioms returning_left_root_eight_fifth_one_low_phase11_prefix
#print axioms checked_left_root_eight_fifth_one_low_phase11_prefix

#print axioms returning_phase8_fifth_small_phase11_pins
end UniformCapLeftTailDynamics
