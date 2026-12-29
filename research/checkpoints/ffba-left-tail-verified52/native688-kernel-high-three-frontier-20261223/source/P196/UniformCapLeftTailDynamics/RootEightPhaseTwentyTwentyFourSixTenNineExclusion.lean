import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenTwoCellBounds
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourSixSevenSevenElevenSources

/-! The correlated v7/t9 phase22 row is excluded by the SAME next
phase24 output11 and complete phase20 head bound. No residual is
assumed to inherit ReturningLeftCap. Both nil and nonempty source
borders retain the original pads and actual reflected exits.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyPrefix PhaseTwentyFourPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySevenTenTwoCellBounds PhaseTwentyFourSixSevenSevenElevenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwentyFourSixTenNineExclusion

private theorem reflected_one_three_seven_image
    (a r z : Nat) (ha : a≤18) (hr : r≤1)
    (hquot : (a+r)/10=1) (hchoice : z=3 ∨ z=7)
    (hhead : (a+1)%10=z) :
    (z=3 ∧ a=12) ∨ (z=7 ∧ a=16) := by
  rcases hchoice with h3|h7
  · exact Or.inl ⟨h3,by omega⟩
  · exact Or.inr ⟨h7,by omega⟩

theorem phase20_phase22_phase24_six_ten_nine_impossible
    (W U A J E R : List Nat)
    (hW : bounded W) (hU : bounded U) (hA : bounded A)
    (hJ : bounded J) (hE : bounded E)
    (hUr : exitCarry U.reverse 1=1)
    (hAr : exitCarry A.reverse 1=1)
    (hAword : A=aligned U 0 1)
    (hJmap : J=paddedScan A 1 1 0 4)
    (hJr : exitCarry J.reverse 1=0)
    (h20 : phase20Prefix W=(7::10::7::9::U)++[16])
    (hEword : E=aligned (6::7::7::J) 1 1)
    (h24 : phase24Prefix E=(5::9::10::11::R)++[4]) : False := by
  obtain ⟨_,_,z,K,L,hJshape,hK,hL,hLword,hRows⟩ :=
    phase24_six_seven_seven_eleven_sources J E R hJ hE hJr hEword h24
  have hzchoice : z=3 ∨ z=7 :=
    hRows.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  cases U with
  | nil =>
    have hAnil : A=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hAword
    have hJ5 : J.headD 0=5 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hJmap
      simpa only [hAnil,paddedScan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.headD_cons,Nat.reduceAdd] using hh
    have h5z : (5:Nat)=z := by
      have hzhead : J.headD 0=z := by simpa only [hJshape,List.headD_cons]
      exact hJ5.symm.trans hzhead
    rcases hzchoice with h3|h7
    · exact (by decide : (5:Nat)≠3) (h5z.trans h3)
    · exact (by decide : (5:Nat)≠7) (h5z.trans h7)
  | cons u B =>
    have hu : u≤18 := hU u List.mem_cons_self
    have hB : bounded B := fun x hx => hU x (List.mem_cons_of_mem u hx)
    let q := exitCarry B.reverse 1
    have hq : q≤1 := exit_bound B.reverse 1 (by decide)
      (fun x hx => hB x (List.mem_reverse.mp hx))
    have hUquot : (u+q)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hUr
    let a := u%10+(u+q)%10
    let M := aligned B (u/10) 1
    have hAshape : A=a::M := by
      simpa only [aligned_cons,Nat.add_zero,a,M,q] using hAword
    have ha : a≤18 := hA a (by rw [hAshape]; exact List.mem_cons_self)
    have hM : bounded M := by
      intro x hx
      apply hA x
      rw [hAshape]
      exact List.mem_cons_of_mem a hx
    let r := exitCarry M.reverse 1
    have hr : r≤1 := exit_bound M.reverse 1 (by decide)
      (fun x hx => hM x (List.mem_reverse.mp hx))
    have hAquot : (a+r)/10=1 := by
      simpa only [hAshape,List.reverse_cons,exit_append,exitCarry,r] using hAr
    have hscan : paddedScan (a::M) 1 1 0 4=z::K := by
      simpa only [hAshape,hJshape] using hJmap.symm
    have hhead : (a+1)%10=z := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hscan
      simpa only [padded_scan_cons,List.headD_cons,Nat.add_zero] using hh
    have hchoices := reflected_one_three_seven_image a r z ha hr hAquot hzchoice hhead
    have hBounds := phase20_seven_ten_two_head_bounds W (u::B) 7 9 hW
      (by decide) (by decide) (by decide) (by decide) h20
    have hu15 : u≤15 := by
      simpa only [List.cons_append,List.headD_cons,Nat.reduceSub,Nat.reduceAdd]
        using hBounds.2.2
    rcases hchoices with ⟨_,ha12⟩|⟨_,ha16⟩
    · have hn : a≠9 := by rw [ha12]; decide
      have hsource := nonnine_cell_unique u 16 0 q 0 hu (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hUquot)
        (by simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using ha12) hn
      have hbad : (16:Nat)≤15 := by simpa only [hsource.1] using hu15
      exact (by decide : ¬(16:Nat)≤15) hbad
    · have hn : a≠9 := by rw [ha16]; decide
      have hsource := nonnine_cell_unique u 18 0 q 0 hu (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hUquot)
        (by simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using ha16) hn
      have hbad : (18:Nat)≤15 := by simpa only [hsource.1] using hu15
      exact (by decide : ¬(18:Nat)≤15) hbad

#print axioms reflected_one_three_seven_image
#print axioms phase20_phase22_phase24_six_ten_nine_impossible
end PhaseTwentyTwentyFourSixTenNineExclusion
end UniformCapLeftTailDynamics
