import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenFiveDeficit
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourThreeSevenTenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourFourThirteenElevenOneSources

/-! The SAME u8 row selects B-head9 and K-head16.
The rejected B-head7 arm uses the existing deficit cut and the shared
low-inlet1 sixth11 inverse. Complete terminal16/4 maps are retained.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyPrefix PhaseThirtyNinePrefixFilters
open PhaseThirtyEightZeroScanReverseObstruction
open PhaseTwentySevenTenTwoCellBounds PhaseTwentySevenTenFiveDeficit
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyFourThreeSevenTenSources PhaseTwentyFourFourThirteenElevenOneSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwentyFourSixTenZeroEightNineSources

theorem phase20_seven_ten_three_zero_eight_complete_cut
    (W B : List Nat) (hW : bounded W)
    (h20 : phase20Prefix W=(7::10::3::0::8::B)++[16]) :
    phase20Prefix W=(7::10::3::0::8::B)++[16] ∧
      ∃ F i p, bounded F ∧ i≤1 ∧
        p+i=8+exitCarry F.reverse 0 ∧ B++[16]=phase38Scan F i p := by
  obtain ⟨_,G,i,p,hG,hi,hs,hm⟩ :=
    phase20_seven_ten_two_complete_cut W (8::B) 3 0 hW
      (by decide) (by decide) (by decide) (by decide) h20
  have hState : p+i=0+exitCarry G.reverse 0 := by
    simpa only [Nat.sub_self] using hs
  have hBpadNe : B++[16]≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hScan : phase38Scan G i p=8::(B++[16]) := by
    simpa only [List.cons_append] using hm.symm
  obtain ⟨a,F,hShape,hF,hiNext,hCut,hNext⟩ :=
    o17_scan_normal_step G (B++[16]) i p 0 8 hG hi hBpadNe
      hState (by decide) (by decide) hScan
  exact ⟨h20,F,(a+i)/10,(a+exitCarry F.reverse 0)%10,hF,hiNext,
    by simpa only [Nat.sub_zero] using hNext,hCut⟩

private theorem aligned_reverse_zero_nine_source
    (C P : List Nat) (hC : bounded C)
    (hCr : exitCarry C.reverse 1=0)
    (hPword : P=aligned C 0 1)
    (hLo : 9≤(C++[16]).headD 0) :
    ∃ E, C=9::E ∧ P=18::aligned E 0 1 := by
  cases C with
  | nil =>
    have hbad : (1:Nat)=0 := by
      simpa only [List.reverse_nil,exitCarry] using hCr
    exact False.elim ((by decide : (1:Nat)≠0) hbad)
  | cons c E =>
    have hE : bounded E := fun x hx => hC x (List.mem_cons_of_mem c hx)
    let q := exitCarry E.reverse 1
    have hq : q≤1 := exit_bound E.reverse 1 (by decide)
      (fun x hx => hE x (List.mem_reverse.mp hx))
    have hquot : (c+q)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hCr
    have hcLo : 9≤c := by
      simpa only [List.cons_append,List.headD_cons] using hLo
    have hc9 : c=9 := by omega
    have hq0 : q=0 := by omega
    have hEr : exitCarry E.reverse 1=0 := hq0
    refine ⟨E,by simpa only [hc9],?_⟩
    simpa only [aligned_cons,hc9,hEr,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hPword

private theorem fourteen_head_after_eighteen
    (P E D : List Nat) (hP : bounded P)
    (hPshape : P=18::E)
    (hMap : D=paddedScan P 1 1 (4+exitCarry P.reverse 1) 4) :
    D.headD 0=14 := by
  have hE : bounded E := by
    intro x hx
    apply hP x
    rw [hPshape]
    exact List.mem_cons_of_mem 18 hx
  have hr : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hdiv : (18+exitCarry E.reverse 1)/10=1 := by omega
  simpa only [hMap,hPshape,padded_scan_cons,List.headD_cons,List.reverse_cons,
    exit_append,exitCarry,hdiv,Nat.reduceAdd,Nat.reduceMod]

theorem phase20_phase22_six_ten_zero_eight_nine_sources
    (W B M K L V : List Nat)
    (hW : bounded W) (hB : bounded B) (hM : bounded M)
    (hBr : exitCarry B.reverse 1=0)
    (hMword : M=aligned B 0 1)
    (hKmap : K=paddedScan M 1 1 (6+exitCarry M.reverse 1) 4)
    (h20 : phase20Prefix W=(7::10::3::0::8::B)++[16])
    (hFifth : FifthTenRows K L (11::V) 7) :
    phase20Prefix W=(7::10::3::0::8::B)++[16] ∧
    M=aligned B 0 1 ∧
    K=paddedScan M 1 1 (6+exitCarry M.reverse 1) 4 ∧
    FifthTenRows K L (11::V) 7 ∧
      ∃ C P D N, bounded C ∧ bounded P ∧ bounded D ∧ bounded N ∧ C≠[] ∧
        B=9::C ∧ exitCarry C.reverse 1=0 ∧
        P=aligned C 0 1 ∧ M=18::P ∧ K=16::D ∧
        D=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 ∧
        exitCarry D.reverse 1=1 ∧ N=aligned D 1 1 ∧ L=13::N ∧
        (11::V)++[4]=paddedScan N 1 0 (3+exitCarry N.reverse 0) 2 ∧
        NextElevenOneRows D N V ∧
        ∃ F i p, bounded F ∧ i≤1 ∧
          p+i=1+exitCarry F.reverse 0 ∧ C++[16]=phase38Scan F i p := by
  refine ⟨h20,hMword,hKmap,hFifth,?_⟩
  obtain ⟨_,F0,i0,p0,hF0,hi0,hState0,hCut0⟩ :=
    phase20_seven_ten_three_zero_eight_complete_cut W B hW h20
  have hLo : 7≤(B++[16]).headD 0 := by
    have hp : 7≤p0 := by omega
    have hh : p0≤(B++[16]).headD 0 := by
      simpa only [hCut0] using o17_scan_head_lower F0 i0 p0
    exact Nat.le_trans hp hh
  have hBne : B≠[] := by
    intro hn
    have hbad : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hBr
    exact (by decide : (1:Nat)≠0) hbad
  obtain ⟨b,C,hBshape⟩ : ∃ b C, B=b::C := by
    cases B with
    | nil => exact False.elim (hBne rfl)
    | cons b C => exact ⟨b,C,rfl⟩
  have hb : b≤18 := hB b (by rw [hBshape]; exact List.mem_cons_self)
  have hb7 : 7≤b := by
    simpa only [hBshape,List.cons_append,List.headD_cons] using hLo
  have hC : bounded C := by
    intro x hx
    apply hB x
    rw [hBshape]
    exact List.mem_cons_of_mem b hx
  let q := exitCarry C.reverse 1
  have hq : q≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hquot : (b+q)/10=0 := by
    simpa only [hBshape,List.reverse_cons,exit_append,exitCarry,q] using hBr
  have hbLt : b<10 := by omega
  have hbqLt : b+q<10 := by omega
  have hbmod : b%10=b := Nat.mod_eq_of_lt hbLt
  have hbqmod : (b+q)%10=b+q := Nat.mod_eq_of_lt hbqLt
  let a := b%10+(b+q)%10
  let P := aligned C (b/10) 1
  have ha14 : 14≤a := by
    dsimp only [a]
    rw [hbmod,hbqmod]
    all_goals omega
  have hMshape : M=a::P := by
    simpa only [hBshape,aligned_cons,Nat.add_zero,a,P,q] using hMword
  have ha : a≤18 := hM a (by rw [hMshape]; exact List.mem_cons_self)
  have hP : bounded P := by
    intro x hx
    apply hM x
    rw [hMshape]
    exact List.mem_cons_of_mem a hx
  let r := exitCarry P.reverse 1
  have hr : r≤1 := exit_bound P.reverse 1 (by decide)
    (fun x hx => hP x (List.mem_reverse.mp hx))
  have hCells : K=((a+1)%10+(6+(a+r)/10))::
      paddedScan P ((a+1)/10) 1 ((a+r)%10) 4 := by
    simpa only [hMshape,padded_scan_cons,List.reverse_cons,
      exit_append,exitCarry,r] using hKmap
  obtain ⟨k,D,N,hKshape,hD,hN,hDne,hRows⟩ := hFifth
  rcases hRows with h32|h36|h712|h716
  · exact False.elim ((by decide : (7:Nat)≠3) h32.1)
  · exact False.elim ((by decide : (7:Nat)≠3) h36.1)
  · rcases h712 with ⟨_,hk12,hDr,hNword,hLshape,hVmap⟩
    have hKhead : K.headD 0=12 := by
      simpa only [hKshape,List.headD_cons] using hk12
    have hRaw : (a+1)%10+(6+(a+r)/10)=12 := by
      simpa only [hCells,List.headD_cons] using hKhead
    have hStateA : (a+1)%10+(a+r)/10=5+1 := by omega
    have hChoice := four_thirteen_eleven_one_odd_choices a r 1 5 ha hr (by decide)
      (Or.inr (Or.inr (Or.inl rfl))) hStateA
    have haFourteen : a=14 := by
      rcases hChoice.1 with hSmall|hLarge
      · have hbad : (14:Nat)≤5 := by simpa only [hSmall] using ha14
        exact False.elim ((by decide : ¬((14:Nat)≤5)) hbad)
      · simpa only [Nat.reduceAdd] using hLarge
    have hSource := nonnine_cell_unique b 7 0 q 0 hb (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [a,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using haFourteen)
      (by change a≠9; rw [haFourteen]; decide)
    have hB7 : B=7::C := by simpa only [hSource.1] using hBshape
    have hCr : exitCarry C.reverse 1=0 := hSource.2
    have hPword : P=aligned C 0 1 := by
      simp only [P,hSource.1,Nat.reduceDiv]
    have hmod : (14+r)%10=4+r := by omega
    have hDmap : D=paddedScan P 1 1 (4+exitCarry P.reverse 1) 4 := by
      have ht := congrArg List.tail (hKshape.symm.trans hCells)
      simpa only [List.tail_cons,haFourteen,Nat.reduceAdd,Nat.reduceDiv,hmod,r]
        using ht
    have hCpadNe : C++[16]≠[] := by
      intro hz
      have hl := congrArg List.length hz
      simp only [List.length_append,List.length_cons,List.length_nil] at hl
      omega
    have hScan7 : phase38Scan F0 i0 p0=(8-1)::(C++[16]) := by
      simpa only [hB7,List.cons_append,Nat.reduceSub] using hCut0.symm
    obtain ⟨G,_,hG,_,_,hGr,hAfter⟩ :=
      scan_deficit_one_step F0 (C++[16]) i0 p0 8 hF0 hi0 hCpadNe
        (by decide) hState0 hScan7
    have hClo : 9≤(C++[16]).headD 0 := by
      simpa only [hAfter] using o17_scan_head_lower G 1 9
    obtain ⟨E,_,hP18⟩ :=
      aligned_reverse_zero_nine_source C P hC hCr hPword hClo
    have hD14 := fourteen_head_after_eighteen P (aligned E 0 1) D hP hP18 hDmap
    have hSix := phase24_four_thirteen_eleven_one_sources D N V hD hN hNword
      (Or.inl ⟨hDr,hVmap⟩)
    obtain ⟨d,E1,F1,hDshape,hE1,hF1,hE1ne,hNext⟩ := hSix.2.2
    have hHeads : D.headD 0=3 ∨ D.headD 0=7 := by
      rcases hNext with h03|h07|h113|h117
      · exact Or.inl (by simpa only [hDshape,List.headD_cons] using h03.2.1)
      · exact Or.inr (by simpa only [hDshape,List.headD_cons] using h07.2.1)
      · exact False.elim ((by decide : (0:Nat)≠1) (hDr.symm.trans h113.1))
      · exact False.elim ((by decide : (0:Nat)≠1) (hDr.symm.trans h117.1))
    rcases hHeads with h3|h7
    · exact False.elim ((by decide : (14:Nat)≠3) (hD14.symm.trans h3))
    · exact False.elim ((by decide : (14:Nat)≠7) (hD14.symm.trans h7))
  · rcases h716 with ⟨_,hk16,hDr,hNword,hLshape,hVmap⟩
    have hKhead : K.headD 0=16 := by
      simpa only [hKshape,List.headD_cons] using hk16
    have hRaw : (a+1)%10+(6+(a+r)/10)=16 := by
      simpa only [hCells,List.headD_cons] using hKhead
    have hStateA : (a+1)%10+(a+r)/10=9+1 := by omega
    have hChoice := four_thirteen_eleven_one_odd_choices a r 1 9 ha hr (by decide)
      (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hStateA
    have haEighteen : a=18 := by
      rcases hChoice.1 with hSmall|hLarge
      · have hbad : (14:Nat)≤9 := by simpa only [hSmall] using ha14
        exact False.elim ((by decide : ¬((14:Nat)≤9)) hbad)
      · simpa only [Nat.reduceAdd] using hLarge
    have hSource := nonnine_cell_unique b 9 0 q 0 hb (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [a,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using haEighteen)
      (by change a≠9; rw [haEighteen]; decide)
    have hB9 : B=9::C := by simpa only [hSource.1] using hBshape
    have hCr : exitCarry C.reverse 1=0 := hSource.2
    have hCne : C≠[] := by
      intro hn
      have hbad : (1:Nat)=0 := by
        simpa only [hn,List.reverse_nil,exitCarry] using hCr
      exact (by decide : (1:Nat)≠0) hbad
    have hPword : P=aligned C 0 1 := by
      simp only [P,hSource.1,Nat.reduceDiv]
    have hM18 : M=18::P := by simpa only [haEighteen] using hMshape
    have hK16 : K=16::D := by simpa only [hk16] using hKshape
    have hmod : (18+r)%10=8+r := by omega
    have hDmap : D=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 := by
      have ht := congrArg List.tail (hKshape.symm.trans hCells)
      simpa only [List.tail_cons,haEighteen,Nat.reduceAdd,Nat.reduceDiv,hmod,r]
        using ht
    have hSix := phase24_four_thirteen_eleven_one_sources D N V hD hN hNword
      (Or.inr ⟨hDr,hVmap⟩)
    have hCpadNe : C++[16]≠[] := by
      intro hz
      have hl := congrArg List.length hz
      simp only [List.length_append,List.length_cons,List.length_nil] at hl
      omega
    have hScan9 : phase38Scan F0 i0 p0=9::(C++[16]) := by
      simpa only [hB9,List.cons_append] using hCut0.symm
    obtain ⟨a0,G,hFshape,hG,hiNext,hCut,hNext⟩ :=
      o17_scan_normal_step F0 (C++[16]) i0 p0 8 9 hF0 hi0 hCpadNe
        hState0 (by decide) (by decide) hScan9
    exact ⟨C,P,D,N,hC,hP,hD,hN,hCne,hB9,hCr,hPword,hM18,hK16,hDmap,
      hDr,hNword,hLshape,hVmap,hSix.2.2,G,(a0+i0)/10,
      (a0+exitCarry G.reverse 0)%10,hG,hiNext,
      by simpa only [Nat.reduceSub] using hNext,hCut⟩

#print axioms phase20_seven_ten_three_zero_eight_complete_cut
#print axioms aligned_reverse_zero_nine_source
#print axioms fourteen_head_after_eighteen
#print axioms phase20_phase22_six_ten_zero_eight_nine_sources
end PhaseTwentyTwentyFourSixTenZeroEightNineSources
end UniformCapLeftTailDynamics
