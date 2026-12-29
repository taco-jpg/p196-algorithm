import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenZeroThreeTwelveSeventhCut

/-! Close the SAME K12 row using the correlated eighth cell.
All terminal16/4 words are retained through the cuts. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentyFourSevenNextTenFifteenSources
open PhaseTwentyTwentyFourSixTenZeroThreeTwelveCut
open PhaseTwentyTwentyFourSixTenZeroThreeTwelveSecondCut
open PhaseTwentyTwentyFourSixTenZeroThreeTwelveSeventhCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourSixTenZeroThreeTwelveExclusion

private theorem aligned_one_nine_reverse_one
    (b q : Nat) (hb : b≤18) (hq : q≤1) (hquot : (b+q)/10=1)
    (hcoeff : (b+1)%10+(b+q)%10=9) : b=14 ∧ q=0 := by
  have hl : (b+1)/10=1 := by omega
  constructor <;> omega

private theorem scan_one_ten_source
    (a r : Nat) (ha : a≤18) (hr : r≤1)
    (hs : (a+1)%10+(a+r)/10=10) : a=18 := by
  have hq : (a+r)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  rcases hl with hl|hl <;> omega

private theorem scan_zero_ten_source
    (a r : Nat) (ha : a≤18) (hr : r≤1)
    (hs : a%10+(a+r)/10=10) : a=9 ∧ r=1 := by
  have hq : (a+r)/10≤1 := by omega
  have hl : a/10=0 ∨ a/10=1 := by omega
  rcases hl with hl|hl <;> constructor <;> omega

private theorem terminal_four_thirteen_head_nine
    (H W : List Nat) (hH : bounded H)
    (hmap : (13::W)++[4]=paddedScan H 0 0 (3+exitCarry H.reverse 0) 2) :
    H.headD 0=9 := by
  cases H with
  | nil =>
    have hbad : (13:Nat)=5 := by
      simpa only [paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.cons_append,
        List.headD_cons,Nat.reduceAdd] using
        congrArg (fun X : List Nat => X.headD 0) hmap
    exact False.elim ((by decide : (13:Nat)≠5) hbad)
  | cons a A =>
    have ha : a≤18 := hH a List.mem_cons_self
    have hA : bounded A := fun x hx => hH x (List.mem_cons_of_mem a hx)
    let r := exitCarry A.reverse 0
    have hr : r≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hh : 13=a%10+(3+(a+r)/10) := by
      simpa only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        List.cons_append,List.headD_cons,Nat.add_zero,r] using
        congrArg (fun X : List Nat => X.headD 0) hmap
    have hs : a%10+(a+r)/10=10 := by omega
    exact (scan_zero_ten_source a r ha hr hs).1

private theorem three_twelve_ten_branch_impossible
    (A T R : List Nat) (hA : bounded A) (hT : bounded T)
    (hState : Terminal16State A 1) (hAr : exitCarry A.reverse 1=1)
    (hTword : T=aligned A 1 1)
    (hmap : 11::R=paddedScan T 0 1 (2+exitCarry T.reverse 1) 4) : False := by
  have hTne : T≠[] := by
    intro hn
    have hbad : (11:Nat)=7 := by
      simpa only [hn,paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons,
        Nat.reduceAdd] using congrArg (fun X : List Nat => X.headD 0) hmap
    exact (by decide : (11:Nat)≠7) hbad
  have hAne := aligned_source_nonempty A T 1 hTword hTne
  obtain ⟨b,C,a,Z,q,hAshape,hb,hC,hqword,hq,haWord,hTshape,ha,hZ,hZword⟩ :=
    aligned_first_cell A T 1 hA hT hTword hAne
  have hb11 : b≤11 := by
    simpa only [hAshape,List.cons_append,List.headD_cons,Nat.reduceAdd] using
      (terminal16_head_bounds A 1 hState).2
  have hquot : (b+q)/10=1 := by
    simpa only [hAshape,List.reverse_cons,exit_append,exitCarry,←hqword] using hAr
  let r := exitCarry Z.reverse 1
  have hr : r≤1 := exit_bound Z.reverse 1 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hh : 11=a%10+(2+(a+r)/10) := by
    simpa only [hTshape,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      List.headD_cons,Nat.add_zero,r] using
      congrArg (fun X : List Nat => X.headD 0) hmap
  have hs : (a+0)%10+(a+r)/10=9+0 := by omega
  have hc := seven_next_odd_choices a r 0 9 ha hr (by decide)
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hs
  rcases hc.1 with ha9|haHigh
  · have hb14 := (aligned_one_nine_reverse_one b q hb hq hquot
      (haWord.symm.trans ha9)).1
    have hbad : (14:Nat)≤11 := by simpa only [hb14] using hb11
    exact (by decide : ¬((14:Nat)≤11)) hbad
  · have ha18 : a=18 := by simpa only [Nat.reduceAdd] using haHigh
    have hnot : (b+1)%10+(b+q)%10≠9 := by rw [←haWord,ha18]; decide
    have hsource := nonnine_cell_unique b 18 1 q 1 hb (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using haWord.symm.trans ha18) hnot
    have hbad : (18:Nat)≤11 := by simpa only [hsource.1] using hb11
    exact (by decide : ¬((18:Nat)≤11)) hbad

private theorem three_twelve_fifteen_branch_impossible
    (A T R H W : List Nat) (hA : bounded A) (hT : bounded T)
    (hR : bounded R) (hH : bounded H)
    (hState : Terminal16State A 6) (hAr : exitCarry A.reverse 1=0)
    (hTword : T=aligned A 1 1) (hRr : exitCarry R.reverse 1=1)
    (hHword : H=aligned R 1 1)
    (hmap : 11::R=paddedScan T 1 1 (1+exitCarry T.reverse 1) 4)
    (hEnd : (13::W)++[4]=paddedScan H 0 0 (3+exitCarry H.reverse 0) 2) :
    False := by
  have hTne : T≠[] := by
    intro hn
    have hbad : (11:Nat)=7 := by
      simpa only [hn,paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons,
        Nat.reduceAdd] using congrArg (fun X : List Nat => X.headD 0) hmap
    exact (by decide : (11:Nat)≠7) hbad
  have hAne := aligned_source_nonempty A T 1 hTword hTne
  obtain ⟨a,B,t,Z,q,hAshape,ha,hB,hqword,hq,htWord,hTshape,ht,hZ,hZword⟩ :=
    aligned_first_cell A T 1 hA hT hTword hAne
  have hquot : (a+q)/10=0 := by
    simpa only [hAshape,List.reverse_cons,exit_append,exitCarry,←hqword] using hAr
  let r := exitCarry Z.reverse 1
  have hr : r≤1 := exit_bound Z.reverse 1 (by decide)
    (fun x hx => hZ x (List.mem_reverse.mp hx))
  have hcells : 11::R=((t+1)%10+(1+(t+r)/10))::
      paddedScan Z ((t+1)/10) 1 ((t+r)%10) 4 := by
    have hh := hmap
    rw [hTshape,padded_scan_cons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,r] using hh
  have hhead : 11=(t+1)%10+(1+(t+r)/10) := (List.cons.inj hcells).1
  have hcut : R=paddedScan Z ((t+1)/10) 1 ((t+r)%10) 4 :=
    (List.cons.inj hcells).2
  have hs : (t+1)%10+(t+r)/10=10 := by omega
  have ht18 : t=18 := scan_one_ten_source t r ht hr hs
  have hnot : (a+1)%10+(a+q)%10≠9 := by rw [←htWord,ht18]; decide
  have hsourceA := nonnine_cell_unique a 8 1 q 1 ha (by decide) (by decide) hq
    (by decide)
    (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
    (by simpa only [Nat.reduceAdd,Nat.reduceMod] using htWord.symm.trans ht18) hnot
  have hA8 : A=8::B := by simpa only [hsourceA.1] using hAshape
  have hBr : exitCarry B.reverse 1=1 := hqword.symm.trans hsourceA.2
  have hZword' : Z=aligned B 0 1 := by
    simpa only [hsourceA.1,Nat.reduceAdd,Nat.reduceDiv] using hZword
  have hStateB : Terminal16State B 2 := by
    have hh := terminal16_normal_step B 6 8
      (by simpa only [hA8] using hState) (by decide) (by decide)
    simpa only [Nat.reduceSub] using hh
  have hmod : (18+r)%10=8+r := by omega
  have hRmap : R=paddedScan Z 1 1 (8+exitCarry Z.reverse 1) 4 := by
    simpa only [ht18,Nat.reduceAdd,Nat.reduceDiv,hmod,r] using hcut
  have hH9 := terminal_four_thirteen_head_nine H W hH hEnd
  have hHne : H≠[] := by
    intro hn
    have hbad : (0:Nat)=9 := by simpa only [hn,List.headD] using hH9
    exact (by decide : (0:Nat)≠9) hbad
  have hRne := aligned_source_nonempty R H 1 hHword hHne
  obtain ⟨d,E,u,L,s,hRshape,hd,hE,hsword,hsBound,huWord,hHshape,hu,hL,hLword⟩ :=
    aligned_first_cell R H 1 hR hH hHword hRne
  have hu9 : u=9 := by simpa only [hHshape,List.headD_cons] using hH9
  have hdquot : (d+s)/10=1 := by
    simpa only [hRshape,List.reverse_cons,exit_append,exitCarry,←hsword] using hRr
  have hd14 := (aligned_one_nine_reverse_one d s hd hsBound hdquot
    (huWord.symm.trans hu9)).1
  have hRhead : R.headD 0=14 := by simp only [hRshape,List.headD_cons,hd14]
  have hBupper := (terminal16_head_bounds B 2 hStateB).2
  have hBne : B≠[] := by
    intro hn
    have hbad : (16:Nat)≤12 := by
      simpa only [hn,List.nil_append,List.headD_cons,Nat.reduceAdd] using hBupper
    exact (by decide : ¬((16:Nat)≤12)) hbad
  obtain ⟨b,C,g,G,k,hBshape,hb,hC,hkword,hk,hgWord,hZshape,hg,hG,hGword⟩ :=
    aligned_first_cell B Z 0 hB hZ hZword' hBne
  have hb12 : b≤12 := by
    simpa only [hBshape,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBupper
  have hbquot : (b+k)/10=1 := by
    simpa only [hBshape,List.reverse_cons,exit_append,exitCarry,←hkword] using hBr
  let j := exitCarry G.reverse 1
  have hj : j≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hlast : 14=(g+1)%10+(8+(g+j)/10) := by
    simpa only [hRhead,hZshape,padded_scan_cons,List.reverse_cons,exit_append,
      exitCarry,List.headD_cons,j] using
      congrArg (fun X : List Nat => X.headD 0) hRmap
  have hgs : (g+1)%10+(g+j)/10=5+1 := by omega
  have hgc := seven_next_odd_choices g j 1 5 hg hj (by decide)
    (Or.inr (Or.inr (Or.inl rfl))) hgs
  rcases hgc.1 with hg5|hgHigh
  · have hng : (b+0)%10+(b+k)%10≠9 := by rw [←hgWord,hg5]; decide
    have hsourceB := nonnine_cell_unique b 12 0 k 1 hb (by decide) (by decide) hk
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hbquot)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hgWord.symm.trans hg5) hng
    have hB12 : B=12::C := by simpa only [hsourceB.1] using hBshape
    have hCr : exitCarry C.reverse 1=1 := hkword.symm.trans hsourceB.2
    have hState12 : Terminal16State ((2+10)::C) 2 := by
      simpa only [Nat.reduceAdd,hB12] using hStateB
    exact terminal16_excess_reverse_impossible C 2 hState12 hC hCr
  · have hg14 : g=14 := by simpa only [Nat.reduceAdd] using hgHigh
    have hng : (b+0)%10+(b+k)%10≠9 := by rw [←hgWord,hg14]; decide
    have hsourceB := nonnine_cell_unique b 17 0 k 0 hb (by decide) (by decide) hk
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hbquot)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hgWord.symm.trans hg14) hng
    have hbad : (17:Nat)≤12 := by simpa only [hsourceB.1] using hb12
    exact (by decide : ¬((17:Nat)≤12)) hbad

theorem phase20_phase22_six_ten_zero_three_twelve_impossible
    (B M C N V : List Nat)
    (hB : bounded B) (hM : bounded M) (hC : bounded C) (hN : bounded N)
    (hState : Terminal16State B 3) (hBr : exitCarry B.reverse 1=1)
    (hMword : M=aligned B 0 1)
    (hKmap : 12::C=paddedScan M 0 1 (7+exitCarry M.reverse 1) 4)
    (hCr : exitCarry C.reverse 1=0) (hNword : N=aligned C 1 1)
    (hVmap : (11::V)++[4]=paddedScan N 0 0 (4+exitCarry N.reverse 0) 2)
    (hPair : (∃ W, V=10::13::W) ∨ (∃ W, V=15::7::W)) : False := by
  obtain ⟨E,M1,D,F,hB12,hE,hEr,hStateE,hM1word,hM1,hM5,hC7,hD,hDne,
      hDr,hFword,hF,hN16,hCmap,hVcut⟩ :=
    three_twelve_first_cut B M C N V hB hM hC hN hState hBr
      hMword hKmap hCr hNword hVmap
  have hCut7 : 7::D=paddedScan M1 0 1 (5+exitCarry M1.reverse 1) 4 := by
    simpa only [hC7] using hCmap
  obtain ⟨hDupper,A,T,hA,hT,hTword,hRows⟩ :=
    three_twelve_second_cut E M1 D hE hM1 hStateE hEr hM1word hCut7
  rcases hPair with ⟨W,hV10⟩|⟨W,hV15⟩
  · have hScan : (10::13::W)++[4]=paddedScan F 1 0
        (6+exitCarry F.reverse 0) 2 := by simpa only [hV10] using hVcut
    obtain ⟨_,R,H,hD11,hR,hRr,hHword,hH,hF3,hEnd⟩ :=
      three_twelve_seventh_cut D F (13::W) 10 hD hF hDr hDupper
        hFword (Or.inl rfl) hScan
    rcases hRows with hTen|hFifteen
    · rcases hTen with ⟨_,hAr,hStateA,_,hDmap⟩
      have hmap : 11::R=paddedScan T 0 1 (2+exitCarry T.reverse 1) 4 := by
        simpa only [hD11] using hDmap
      exact three_twelve_ten_branch_impossible A T R hA hT hStateA hAr hTword hmap
    · rcases hFifteen with ⟨_,hAr,hStateA,_,hDmap⟩
      have hmap : 11::R=paddedScan T 1 1 (1+exitCarry T.reverse 1) 4 := by
        simpa only [hD11] using hDmap
      exact three_twelve_fifteen_branch_impossible A T R H W hA hT hR hH
        hStateA hAr hTword hRr hHword hmap hEnd
  · have hScan : (15::7::W)++[4]=paddedScan F 1 0
        (6+exitCarry F.reverse 0) 2 := by simpa only [hV15] using hVcut
    have hy10 := (three_twelve_seventh_cut D F (7::W) 15 hD hF hDr hDupper
      hFword (Or.inr rfl) hScan).1
    exact (by decide : (15:Nat)≠10) hy10

#print axioms aligned_one_nine_reverse_one
#print axioms scan_one_ten_source
#print axioms scan_zero_ten_source
#print axioms terminal_four_thirteen_head_nine
#print axioms three_twelve_ten_branch_impossible
#print axioms three_twelve_fifteen_branch_impossible
#print axioms phase20_phase22_six_ten_zero_three_twelve_impossible
end PhaseTwentyTwentyFourSixTenZeroThreeTwelveExclusion
end UniformCapLeftTailDynamics
