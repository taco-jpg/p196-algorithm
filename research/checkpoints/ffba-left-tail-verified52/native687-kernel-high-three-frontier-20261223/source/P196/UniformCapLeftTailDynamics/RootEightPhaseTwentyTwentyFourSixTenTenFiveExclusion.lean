import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenFiveDeficit
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourThreeSevenTenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourFourThirteenElevenSources
import Lean.PrivateName

/-! The SAME v7/t10/u5 residual is incompatible with the actual next11.
Every use keeps B, its aligned M, the complete K scan and terminal16/4.
The existing deficit and excess cells are reused without a new census.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyPrefix PhaseThirtyNinePrefixFilters
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySevenTenTwoCellBounds PhaseTwentySevenTenFiveDeficit
open PhaseTwentyFourThreeSevenTenSources PhaseTwentyFourFourThirteenElevenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "u5_deficit_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenFiveDeficit
    `UniformCapLeftTailDynamics.PhaseTwentySevenTenFiveDeficit.deficit_one_cell))
macro "u5_excess_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.excess_ten_cell))

namespace PhaseTwentyTwentyFourSixTenTenFiveExclusion

private theorem padded_head_lower (A : List Nat) (i j p t : Nat) :
    p≤(paddedScan A i j p t).headD 0 := by
  cases A with
  | nil =>
    simp only [paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
      List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons]
    omega
  | cons a A =>
    rw [padded_scan_cons]
    simp only [List.headD_cons]
    all_goals omega

private theorem padded_four_head_upper (A : List Nat) (i j p : Nat)
    (hi : i≤1) :
    (paddedScan A i j p 4).headD 0≤p+9 := by
  cases A with
  | nil =>
    simp only [paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
      List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons]
    omega
  | cons a A =>
    rw [padded_scan_cons]
    simp only [List.headD_cons]
    have hm : (a+i)%10<10 := Nat.mod_lt (a+i) (by decide)
    omega

theorem phase20_seven_ten_seven_ten_five_eleven_head_upper
    (W E : List Nat) (hW : bounded W)
    (h20 : phase20Prefix W=(7::10::7::10::5::11::E)++[16]) :
    phase20Prefix W=(7::10::7::10::5::11::E)++[16] ∧
      (E++[16]).headD 0≤11 := by
  obtain ⟨_,F,A,i,p,hF,hA,hFshape,hi,hp,hAr,hstate,hcut,hBcut⟩ :=
    phase20_seven_ten_seven_ten_five_complete_cut W (11::E) hW h20
  have hs : 9+1=10+exitCarry A.reverse 0 := by
    simp only [hAr,Nat.reduceAdd]
  have hm : phase38Scan A 1 9=11::(E++[16]) := by
    simpa only [List.cons_append] using hBcut.symm
  have hne : E++[16]≠[] := by
    intro hn
    have hl := congrArg List.length hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨a,G,hAshape,hG,hiG,hGcut,hGstate⟩ :=
    o17_scan_normal_step A (E++[16]) 1 9 10 11 hA (by decide) hne hs
      (by decide) (by decide) hm
  have hsG : (a+exitCarry G.reverse 0)%10+(a+1)/10=
      1+exitCarry G.reverse 0 := by
    simpa only [Nat.reduceSub] using hGstate
  have hu := seven_ten_scan_head_upper G ((a+1)/10)
    ((a+exitCarry G.reverse 0)%10) 1 hG hsG
  exact ⟨h20,by simpa only [←hGcut,Nat.reduceAdd] using hu⟩

private theorem aligned_zero_one_three_source
    (B M N : List Nat) (hB : bounded B)
    (hBr : exitCarry B.reverse 1=1)
    (hMword : M=aligned B 0 1) (hMshape : M=3::N) :
    ∃ C, B=11::C ∧ bounded C ∧ exitCarry C.reverse 1=1 ∧
      N=aligned C 1 1 := by
  cases B with
  | nil =>
    have hh : ([]:List Nat)=3::N := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using
        hMword.symm.trans hMshape
    cases hh
  | cons b C =>
    have hb : b≤18 := hB b List.mem_cons_self
    have hC : bounded C := fun x hx => hB x (List.mem_cons_of_mem b hx)
    let q := exitCarry C.reverse 1
    have hq : q≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hquot : (b+q)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hBr
    have hc : 3::N=(b%10+(b+q)%10)::aligned C (b/10) 1 := by
      simpa only [aligned_cons,Nat.add_zero,q] using hMshape.symm.trans hMword
    have hhead : b%10+(b+q)%10=3 := (List.cons.inj hc).1.symm
    have hn : b%10+(b+q)%10≠9 := by rw [hhead]; decide
    have hsource := nonnine_cell_unique b 11 0 q 1 hb (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hhead) hn
    have hNword : N=aligned C 1 1 := by
      simpa only [hsource.1,Nat.reduceDiv] using (List.cons.inj hc).2
    exact ⟨C,by rw [hsource.1],hC,hsource.2,hNword⟩

private theorem aligned_one_one_nine_head
    (C N : List Nat) (hC : bounded C)
    (hCr : exitCarry C.reverse 1=1)
    (hNword : N=aligned C 1 1) (hNhead : N.headD 0=9) :
    C.headD 0=14 := by
  cases C with
  | nil =>
    have hbad : (0:Nat)=9 := by
      simpa only [hNword,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,
        List.zipWith_nil_left,List.headD] using hNhead
    exact False.elim ((by decide : (0:Nat)≠9) hbad)
  | cons c E =>
    have hc : c≤18 := hC c List.mem_cons_self
    have hE : bounded E := fun x hx => hC x (List.mem_cons_of_mem c hx)
    let q := exitCarry E.reverse 1
    have hq : q≤1 := exit_bound E.reverse 1 (by decide)
      (fun x hx => hE x (List.mem_reverse.mp hx))
    have hquot : (c+q)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hCr
    have hh : (c+1)%10+(c+q)%10=9 := by
      simpa only [hNword,aligned_cons,List.headD_cons,q] using hNhead
    have hneutral := (neutral_cell c 1 q hc (by decide) hq).mp hh
    rw [hquot] at hneutral
    have hc14 : c=14 := by
      rcases hneutral with hHold|hMove
      · exact False.elim ((by decide : ¬canHold 2) hHold.2.1)
      · exact hMove.1
    simpa only [List.headD_cons] using hc14

private theorem small_tail_remainders (r : Nat) (hr : r≤1) :
    (3+r)%10=3+r ∧ (12+r)%10=2+r := by
  constructor <;> omega

private theorem three_tail_high_source
    (N D : List Nat) (hN : bounded N)
    (hDmap : D=paddedScan N 0 1 (3+exitCarry N.reverse 1) 4)
    (hDheads : D.headD 0=13 ∨ D.headD 0=18) :
    ∃ F, N=9::F ∧ bounded F ∧ exitCarry F.reverse 1=1 ∧
      D=13::paddedScan F 0 1 0 4 := by
  have hr : exitCarry N.reverse 1≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hu := padded_four_head_upper N 0 1 (3+exitCarry N.reverse 1) (by decide)
  have hUpper : D.headD 0≤13 := by
    rw [hDmap]
    all_goals omega
  have hD13 : D.headD 0=13 := by
    rcases hDheads with h13|h18
    · exact h13
    · have hbad : (18:Nat)≤13 := by simpa only [h18] using hUpper
      exact False.elim ((by decide : ¬(18:Nat)≤13) hbad)
  cases N with
  | nil =>
    have hbad : (8:Nat)=13 := by
      simpa only [hDmap,paddedScan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.headD_cons,Nat.reduceAdd] using hD13
    exact False.elim ((by decide : (8:Nat)≠13) hbad)
  | cons a F =>
    have ha : a≤18 := hN a List.mem_cons_self
    have hF : bounded F := fun x hx => hN x (List.mem_cons_of_mem a hx)
    let e := exitCarry F.reverse 1
    have he : e≤1 := exit_bound F.reverse 1 (by decide)
      (fun x hx => hF x (List.mem_reverse.mp hx))
    have hh : a%10+(3+(a+e)/10)=13 := by
      simpa only [hDmap,padded_scan_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,Nat.add_zero,e] using hD13
    have hc := u5_excess_cell a 0 e (3+(a+e)/10) 3 ha (by decide) he
      (by simp only [Nat.add_zero])
      (by simpa only [Nat.add_zero,Nat.reduceAdd] using hh)
    have hFe : exitCarry F.reverse 1=1 := hc.2.2
    have hDword : D=13::paddedScan F 0 1 0 4 := by
      simpa only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        hc.1,hFe,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hDmap
    exact ⟨F,by rw [hc.1],hF,hFe,hDword⟩

theorem phase20_phase22_phase24_six_ten_ten_five_impossible
    (W B M K L V : List Nat)
    (hW : bounded W) (hB : bounded B) (hM : bounded M)
    (hBr : exitCarry B.reverse 1=1)
    (hMword : M=aligned B 0 1)
    (hKmap : K=paddedScan M 1 1 (2+exitCarry M.reverse 1) 4)
    (hFifth : FifthTenRows K L (11::V) 3)
    (h20 : phase20Prefix W=(7::10::7::10::5::B)++[16]) : False := by
  obtain ⟨k,D,N,hKshape,hD,hN,hDne,hRows⟩ := hFifth
  have hLowRows :
      (k=2 ∧ exitCarry D.reverse 1=0 ∧ N=aligned D 0 1 ∧ L=4::N ∧
        (11::V)++[4]=paddedScan N 0 0 (4+exitCarry N.reverse 0) 2) ∨
      (k=6 ∧ exitCarry D.reverse 1=1 ∧ N=aligned D 0 1 ∧ L=13::N ∧
        (11::V)++[4]=paddedScan N 1 0 (3+exitCarry N.reverse 0) 2) := by
    rcases hRows with h2|h6|h12|h16
    · exact Or.inl h2.2
    · exact Or.inr h6.2
    · exact False.elim ((by decide : (3:Nat)≠7) h12.1)
    · exact False.elim ((by decide : (3:Nat)≠7) h16.1)
  have hNword : N=aligned D 0 1 := by
    rcases hLowRows with h2|h6
    · exact h2.2.2.1
    · exact h6.2.2.1
  have hSixth := phase24_four_thirteen_eleven_sources D N V hD hN hNword
    (by
      rcases hLowRows with ⟨_,hr,_,_,hm⟩|⟨_,hr,_,_,hm⟩
      · exact Or.inl ⟨hr,hm⟩
      · exact Or.inr ⟨hr,hm⟩)
  have hDchoices :
      (exitCarry D.reverse 1=0 ∧ (D.headD 0=3 ∨ D.headD 0=8)) ∨
      (exitCarry D.reverse 1=1 ∧ (D.headD 0=13 ∨ D.headD 0=18)) := by
    obtain ⟨d,C,F,hDword,_,_,_,h6Rows⟩ := hSixth.2.2
    rcases h6Rows with h3|h8|h13|h18
    · exact Or.inl ⟨h3.1,Or.inl (by simpa only [hDword,List.headD_cons] using h3.2.1)⟩
    · exact Or.inl ⟨h8.1,Or.inr (by simpa only [hDword,List.headD_cons] using h8.2.1)⟩
    · exact Or.inr ⟨h13.1,Or.inl (by simpa only [hDword,List.headD_cons] using h13.2.1)⟩
    · exact Or.inr ⟨h18.1,Or.inr (by simpa only [hDword,List.headD_cons] using h18.2.1)⟩
  have hKsmall : K.headD 0≤6 := by
    rcases hLowRows with h2|h6
    · simpa only [hKshape,List.headD_cons,h2.1] using (by decide : (2:Nat)≤6)
    · simpa only [hKshape,List.headD_cons,h6.1] using (Nat.le_refl 6)
  have hMne : M≠[] := by
    intro hn
    have hh : K.headD 0=8 := by
      simpa only [hn,paddedScan,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.headD_cons,Nat.reduceAdd] using
        congrArg (fun X : List Nat => X.headD 0) hKmap
    have hbad : (8:Nat)≤6 := by simpa only [hh] using hKsmall
    exact (by decide : ¬(8:Nat)≤6) hbad
  obtain ⟨a,P,hMshape⟩ : ∃ a P, M=a::P := by
    cases M with
    | nil => exact False.elim (hMne rfl)
    | cons a P => exact ⟨a,P,rfl⟩
  have ha : a≤18 := hM a (by rw [hMshape]; exact List.mem_cons_self)
  have hP : bounded P := by
    intro x hx
    apply hM x
    rw [hMshape]
    exact List.mem_cons_of_mem a hx
  let r := exitCarry P.reverse 1
  have hr : r≤1 := exit_bound P.reverse 1 (by decide)
    (fun x hx => hP x (List.mem_reverse.mp hx))
  have hKcells : ((a+1)%10+(2+(a+r)/10))::
      paddedScan P ((a+1)/10) 1 ((a+r)%10) 4=k::D := by
    have hh := hKmap.symm.trans hKshape
    rw [hMshape,padded_scan_cons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,r] using hh
  have hKhead : (a+1)%10+(2+(a+r)/10)=k := (List.cons.inj hKcells).1
  have hKtail : paddedScan P ((a+1)/10) 1 ((a+r)%10) 4=D :=
    (List.cons.inj hKcells).2
  rcases hLowRows with ⟨hk2,hDr,_,_,_⟩|⟨hk6,hDr,_,_,_⟩
  · have hh : (a+1)%10+(2+(a+r)/10)=2 := by simpa only [hk2] using hKhead
    have hc := u5_deficit_cell a 1 r (2+(a+r)/10) 3 ha (by decide) hr
      (by decide) (Nat.add_right_comm 2 ((a+r)/10) 1)
      (by simpa only [Nat.reduceSub] using hh.symm)
    have ha9 : a=9 := hc.1
    have hr0 : r=0 := hc.2.2.1
    have hDmap : D=paddedScan P 1 1 9 4 := by
      simpa only [ha9,hr0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hKtail.symm
    have hDsmall : D.headD 0≤8 := by
      rcases hDchoices with h0|h1
      · rcases h0.2 with h3|h8
        · simpa only [h3] using (by decide : (3:Nat)≤8)
        · simpa only [h8] using (Nat.le_refl 8)
      · exact False.elim ((by decide : (0:Nat)≠1) (hDr.symm.trans h1.1))
    have hDlower : 9≤D.headD 0 := by
      simpa only [←hDmap] using padded_head_lower P 1 1 9 4
    exact (by decide : ¬(9:Nat)≤8) (Nat.le_trans hDlower hDsmall)
  · have hh : (a+1)%10+(2+(a+r)/10)=6 := by simpa only [hk6] using hKhead
    have hs : (a+1)%10+(a+r)/10=3+1 :=
      Nat.add_left_cancel
        (show 2+((a+1)%10+(a+r)/10)=2+(3+1) from
          (Nat.add_left_comm 2 ((a+1)%10) ((a+r)/10)).trans hh)
    have hc := four_thirteen_eleven_odd_choices a r 1 3 ha hr (by decide)
      (Or.inr (Or.inl rfl)) hs
    have hDheads : D.headD 0=13 ∨ D.headD 0=18 := by
      rcases hDchoices with h0|h1
      · exact False.elim ((by decide : (1:Nat)≠0) (hDr.symm.trans h0.1))
      · exact h1.2
    rcases hc.1 with ha3|haHigh
    · have hM3 : M=3::P := by simpa only [ha3] using hMshape
      have hDmap : D=paddedScan P 0 1 (3+r) 4 := by
        simpa only [ha3,Nat.reduceAdd,Nat.reduceDiv,(small_tail_remainders r hr).1]
          using hKtail.symm
      obtain ⟨C,hBshape,hC,hCr,hPword⟩ :=
        aligned_zero_one_three_source B M P hB hBr hMword hM3
      obtain ⟨F,hPshape,hF,hFr,hDword⟩ := three_tail_high_source P D hP hDmap hDheads
      have hC14 : C.headD 0=14 := aligned_one_one_nine_head C P hC hCr hPword
        (by simp only [hPshape,List.headD_cons])
      have hCBound := (phase20_seven_ten_seven_ten_five_eleven_head_upper W C hW
        (by simpa only [hBshape] using h20)).2
      cases C with
      | nil =>
        have hbad : (0:Nat)=14 := by simpa only [List.headD] using hC14
        exact (by decide : (0:Nat)≠14) hbad
      | cons c E =>
        have hc14 : c=14 := by simpa only [List.headD_cons] using hC14
        have hbad : (14:Nat)≤11 := by
          simpa only [List.cons_append,List.headD_cons,hc14] using hCBound
        exact (by decide : ¬(14:Nat)≤11) hbad
    · have ha12 : a=12 := by simpa only [Nat.reduceAdd] using haHigh
      have hDmap : D=paddedScan P 1 1 (2+r) 4 := by
        simpa only [ha12,Nat.reduceAdd,Nat.reduceDiv,(small_tail_remainders r hr).2]
          using hKtail.symm
      have hu := padded_four_head_upper P 1 1 (2+r) (by decide)
      have hD12 : D.headD 0≤12 := by
        rw [hDmap]
        exact Nat.le_trans hu (Nat.add_le_add_right (Nat.add_le_add_left hr 2) 9)
      rcases hDheads with h13|h18
      · have hbad : (13:Nat)≤12 := by simpa only [h13] using hD12
        exact (by decide : ¬(13:Nat)≤12) hbad
      · have hbad : (18:Nat)≤12 := by simpa only [h18] using hD12
        exact (by decide : ¬(18:Nat)≤12) hbad

#print axioms padded_head_lower
#print axioms padded_four_head_upper
#print axioms phase20_seven_ten_seven_ten_five_eleven_head_upper
#print axioms aligned_zero_one_three_source
#print axioms aligned_one_one_nine_head
#print axioms small_tail_remainders
#print axioms three_tail_high_source
#print axioms phase20_phase22_phase24_six_ten_ten_five_impossible
end PhaseTwentyTwentyFourSixTenTenFiveExclusion
end UniformCapLeftTailDynamics
