import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoSixTenZeroThreeSevenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenTwoCellBounds
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourThreeSevenTenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourFourThirteenElevenSources

/-! Exclude the SAME v3/t0/u6 row by the complete phase20 cut and the
shared fifth10/sixth11 residuals. Both terminal16/4 maps keep their suffixes.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyPrefix PhaseThirtyNinePrefixFilters
open PhaseThirtyEightZeroScanReverseObstruction
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwoSixTenZeroThreeSevenSources PhaseTwentySevenTenTwoCellBounds
open PhaseTwentyFourThreeSevenTenSources PhaseTwentyFourFourThirteenElevenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwentyFourSixTenZeroSixExclusion

private theorem low_two_scan_head_upper (N : List Nat) (hN : bounded N) :
    (paddedScan N 1 1 (2+exitCarry N.reverse 1) 4).headD 0≤12 := by
  have hr : exitCarry N.reverse 1≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  cases N with
  | nil =>
    simpa only [paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
      List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons]
      using (by decide : (8:Nat)≤12)
  | cons n E =>
    have hmod : (n+1)%10<10 := Nat.mod_lt _ (by decide)
    have hhead :
        (paddedScan (n::E) 1 1 (2+exitCarry (n::E).reverse 1) 4).headD 0=
          (n+1)%10+(2+exitCarry (n::E).reverse 1) := by
      simp only [padded_scan_cons,List.headD_cons]
    all_goals omega

private theorem six_zero_second_head_bounds
    (W B M K : List Nat) (hW : bounded W) (hB : bounded B) (hM : bounded M)
    (hBr : exitCarry B.reverse 1=0)
    (hMword : M=aligned B 0 1)
    (hKmap : K=paddedScan M 1 1 (2+exitCarry M.reverse 1) 4)
    (hKheads : K.headD 0=2 ∨ K.headD 0=6)
    (h20 : phase20Prefix W=(7::10::3::0::6::B)++[16]) :
    K.headD 0=6 ∧ K.tail.headD 0≤12 := by
  obtain ⟨_,F,i,p,hF,hi,hs,hm⟩ :=
    phase20_seven_ten_two_complete_cut W (6::B) 3 0 hW
      (by decide) (by decide) (by decide) (by decide) h20
  have hstate0 : p+i=0+exitCarry F.reverse 0 := by
    simpa only [Nat.sub_self] using hs
  have hBpadNe : B++[16]≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hscan : phase38Scan F i p=6::(B++[16]) := by
    simpa only [List.cons_append] using hm.symm
  obtain ⟨a0,F1,hFshape,hF1,hi1,hrest,hstate1⟩ :=
    o17_scan_normal_step F (B++[16]) i p 0 6 hF hi hBpadNe
      hstate0 (by decide) (by decide) hscan
  let i1 := (a0+i)/10
  let p1 := (a0+exitCarry F1.reverse 0)%10
  have hstate : p1+i1=6+exitCarry F1.reverse 0 := hstate1
  have hi1bound : i1≤1 := hi1
  have hcutB : B++[16]=phase38Scan F1 i1 p1 := hrest
  have hlower : 5≤(B++[16]).headD 0 := by
    have hh := o17_scan_head_lower F1 i1 p1
    have hhead : p1≤(B++[16]).headD 0 := by
      simpa only [←hcutB] using hh
    omega
  have hBne : B≠[] := by
    intro hn
    have hbad : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hBr
    exact (by decide : (1:Nat)≠0) hbad
  obtain ⟨b,E,hBshape⟩ : ∃ b E, B=b::E := by
    cases B with
    | nil => exact False.elim (hBne rfl)
    | cons b E => exact ⟨b,E,rfl⟩
  have hb : b≤18 := hB b (by rw [hBshape]; exact List.mem_cons_self)
  have hb5 : 5≤b := by
    simpa only [hBshape,List.cons_append,List.headD_cons] using hlower
  have hE : bounded E := by
    intro x hx
    apply hB x
    rw [hBshape]
    exact List.mem_cons_of_mem b hx
  let q := exitCarry E.reverse 1
  have hq : q≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hquot : (b+q)/10=0 := by
    simpa only [hBshape,List.reverse_cons,exit_append,exitCarry,q] using hBr
  let a := b%10+(b+q)%10
  let N := aligned E (b/10) 1
  have hMshape : M=a::N := by
    simpa only [hBshape,aligned_cons,Nat.add_zero,a,N,q] using hMword
  have ha : a≤18 := hM a (by rw [hMshape]; exact List.mem_cons_self)
  have hN : bounded N := by
    intro x hx
    apply hM x
    rw [hMshape]
    exact List.mem_cons_of_mem a hx
  let r := exitCarry N.reverse 1
  have hr : r≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hcells : K=((a+1)%10+(2+(a+r)/10))::
      paddedScan N ((a+1)/10) 1 ((a+r)%10) 4 := by
    simpa only [hMshape,padded_scan_cons,List.reverse_cons,
      exit_append,exitCarry,r] using hKmap
  have hraw : K.headD 0=(a+1)%10+(2+(a+r)/10) := by
    simpa only [hcells,List.headD_cons]
  rcases hKheads with hk2|hk6
  · have hzero : (a+1)%10+(a+r)/10=0 := by omega
    have ha9 : a=9 := by omega
    have hbqLt : b+q<10 := by omega
    have hbLt : b<10 := by omega
    have hbmod : b%10=b := Nat.mod_eq_of_lt hbLt
    have hbqmod : (b+q)%10=b+q := Nat.mod_eq_of_lt hbqLt
    have hb4 : b=4 := by
      dsimp only [a] at ha9
      rw [hbmod,hbqmod] at ha9
      omega
    exact False.elim (by omega)
  · have hstateA : (a+1)%10+(a+r)/10=3+1 := by omega
    have hc := six_ten_zero_odd_choices a r 1 3 ha hr (by decide)
      (Or.inr (Or.inl rfl)) hstateA
    rcases hc.1 with ha3|haHigh
    · have hn : a≠9 := by rw [ha3]; decide
      have hsource := nonnine_cell_unique b 1 0 q 1 hb (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
        (by simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using ha3) hn
      have hbad : (5:Nat)≤1 := by simpa only [hsource.1] using hb5
      exact False.elim ((by decide : ¬((5:Nat)≤1)) hbad)
    · have ha12 : a=12 := by simpa only [Nat.reduceAdd] using haHigh
      have hmod : (12+r)%10=2+r := by omega
      have hdiv : (12+r)/10=1 := by omega
      have hKshape : K=6::paddedScan N 1 1 (2+r) 4 := by
        simpa only [ha12,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hmod,hdiv]
          using hcells
      refine ⟨hk6,?_⟩
      simpa only [hKshape,List.tail_cons,r] using low_two_scan_head_upper N hN

theorem phase20_phase22_six_ten_zero_six_impossible
    (W B M K L V : List Nat)
    (hW : bounded W) (hB : bounded B) (hM : bounded M)
    (hBr : exitCarry B.reverse 1=0)
    (hMword : M=aligned B 0 1)
    (hKmap : K=paddedScan M 1 1 (2+exitCarry M.reverse 1) 4)
    (h20 : phase20Prefix W=(7::10::3::0::6::B)++[16])
    (hFifth : FifthTenRows K L (11::V) 3) : False := by
  obtain ⟨k,C,N,hKword,hC,hN,hCne,hRows⟩ := hFifth
  have hKheads : K.headD 0=2 ∨ K.headD 0=6 := by
    rcases hRows with h32|h36|h712|h716
    · exact Or.inl (by simpa only [hKword,List.headD_cons] using h32.2.1)
    · exact Or.inr (by simpa only [hKword,List.headD_cons] using h36.2.1)
    · exact False.elim ((by decide : (3:Nat)≠7) h712.1)
    · exact False.elim ((by decide : (3:Nat)≠7) h716.1)
  have hBounds := six_zero_second_head_bounds W B M K hW hB hM hBr
    hMword hKmap hKheads h20
  rcases hRows with h32|h36|h712|h716
  · have hk2 : K.headD 0=2 := by
      simpa only [hKword,List.headD_cons] using h32.2.1
    exact (by decide : (6:Nat)≠2) (hBounds.1.symm.trans hk2)
  · rcases h36 with ⟨_,hk6,hCr,hNword,hLshape,hVmap⟩
    have hCupper : C.headD 0≤12 := by
      simpa only [hKword,List.tail_cons] using hBounds.2
    have hSix := phase24_four_thirteen_eleven_sources C N V hC hN hNword
      (Or.inr ⟨hCr,hVmap⟩)
    obtain ⟨d,D,F,hCshape,hD,hF,hDne,hNext⟩ := hSix.2.2
    rcases hNext with h03|h08|h113|h118
    · exact (by decide : (1:Nat)≠0) (hCr.symm.trans h03.1)
    · exact (by decide : (1:Nat)≠0) (hCr.symm.trans h08.1)
    · have hbad : (13:Nat)≤12 := by
        simpa only [hCshape,List.headD_cons,h113.2.1] using hCupper
      exact (by decide : ¬((13:Nat)≤12)) hbad
    · have hbad : (18:Nat)≤12 := by
        simpa only [hCshape,List.headD_cons,h118.2.1] using hCupper
      exact (by decide : ¬((18:Nat)≤12)) hbad
  · exact (by decide : (3:Nat)≠7) h712.1
  · exact (by decide : (3:Nat)≠7) h716.1

#print axioms low_two_scan_head_upper
#print axioms six_zero_second_head_bounds
#print axioms phase20_phase22_six_ten_zero_six_impossible
end PhaseTwentyTwentyFourSixTenZeroSixExclusion
end UniformCapLeftTailDynamics
