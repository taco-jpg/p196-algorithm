import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenZeroThreeTwelveSecondCut

/-! SAME seventh-cell cut; the actual10/15 disjunction remains coupled
to the aligned source and complete terminal4 suffix. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentyFourSevenNextTenFifteenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourSixTenZeroThreeTwelveSeventhCut

private theorem low_port_one_upper_twelve_source
    (b q f : Nat) (hb : b≤18) (hq : q≤1) (hb12 : b≤12)
    (hquot : (b+q)/10=1)
    (hcoeff : (b+0)%10+(b+q)%10=f)
    (hf : f=3 ∨ f=12 ∨ f=8 ∨ f=17) :
    b=11 ∧ q=1 ∧ f=3 := by
  rcases hf with hf3|hf12|hf8|hf17
  · have hn : (b+0)%10+(b+q)%10≠9 := by rw [hcoeff,hf3]; decide
    have hs := nonnine_cell_unique b 11 0 q 1 hb (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcoeff.trans hf3) hn
    exact ⟨hs.1,hs.2,hf3⟩
  · have hn : (b+0)%10+(b+q)%10≠9 := by rw [hcoeff,hf12]; decide
    have hs := nonnine_cell_unique b 16 0 q 0 hb (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcoeff.trans hf12) hn
    have hbad : (16:Nat)≤12 := by simpa only [hs.1] using hb12
    exact False.elim ((by decide : ¬((16:Nat)≤12)) hbad)
  · have hn : (b+0)%10+(b+q)%10≠9 := by rw [hcoeff,hf8]; decide
    have hs := nonnine_cell_unique b 14 0 q 0 hb (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcoeff.trans hf8) hn
    have hbad : (14:Nat)≤12 := by simpa only [hs.1] using hb12
    exact False.elim ((by decide : ¬((14:Nat)≤12)) hbad)
  · have hn : (b+0)%10+(b+q)%10≠9 := by rw [hcoeff,hf17]; decide
    have hs := nonnine_cell_unique b 18 0 q 1 hb (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hcoeff.trans hf17) hn
    have hbad : (18:Nat)≤12 := by simpa only [hs.1] using hb12
    exact False.elim ((by decide : ¬((18:Nat)≤12)) hbad)

theorem three_twelve_seventh_cut
    (D F Z : List Nat) (y : Nat) (hD : bounded D) (hF : bounded F)
    (hDr : exitCarry D.reverse 1=1) (hDupper : D.headD 0≤12)
    (hFword : F=aligned D 0 1) (hy : y=10 ∨ y=15)
    (hscan : (y::Z)++[4]=paddedScan F 1 0 (6+exitCarry F.reverse 0) 2) :
    y=10 ∧ ∃ R H, D=11::R ∧ bounded R ∧ exitCarry R.reverse 1=1 ∧
      H=aligned R 1 1 ∧ bounded H ∧ F=3::H ∧
      Z++[4]=paddedScan H 0 0 (3+exitCarry H.reverse 0) 2 := by
  have hScan7 : (y::Z)++[4]=paddedScan F 1 0 (7-1+exitCarry F.reverse 0) 2 := by
    simpa only [Nat.reduceSub] using hscan
  obtain ⟨_,f,H,hFshape,hH,hf,hcut,hRows⟩ :=
    phase24_seventh_image_sources F Z 1 y hF (by decide) hy hScan7
  have hFne : F≠[] := by
    intro hn
    have hh : f::H=[] := hFshape.symm.trans hn
    exact List.noConfusion hh
  have hDne := aligned_source_nonempty D F 0 hFword hFne
  obtain ⟨d,R,a,N,q,hDshape,hd,hR,hqword,hq,haWord,hFshape2,ha,hN,hNword⟩ :=
    aligned_first_cell D F 0 hD hF hFword hDne
  have hCons : a::N=f::H := hFshape2.symm.trans hFshape
  have haEq : a=f := (List.cons.inj hCons).1
  have hTailEq : N=H := (List.cons.inj hCons).2
  have hd12 : d≤12 := by simpa only [hDshape,List.headD_cons] using hDupper
  have hquot : (d+q)/10=1 := by
    simpa only [hDshape,List.reverse_cons,exit_append,exitCarry,←hqword] using hDr
  have hcoeff : (d+0)%10+(d+q)%10=f := haWord.symm.trans haEq
  have hfCases : f=3 ∨ f=12 ∨ f=8 ∨ f=17 := by
    rcases hRows with h10|h15
    · rcases h10.2.1 with h3|h12
      · exact Or.inl h3
      · exact Or.inr (Or.inl h12)
    · rcases h15.2.1 with h8|h17
      · exact Or.inr (Or.inr (Or.inl h8))
      · exact Or.inr (Or.inr (Or.inr h17))
  have hs := low_port_one_upper_twelve_source d q f hd hq hd12 hquot hcoeff hfCases
  have hy10 : y=10 := by
    rcases hRows with h10|h15
    · exact h10.1
    · rcases h15.2.1 with h8|h17
      · exact False.elim ((by decide : (3:Nat)≠8) (hs.2.2.symm.trans h8))
      · exact False.elim ((by decide : (3:Nat)≠17) (hs.2.2.symm.trans h17))
  have hD11 : D=11::R := by simpa only [hs.1] using hDshape
  have hRr : exitCarry R.reverse 1=1 := hqword.symm.trans hs.2.1
  have hHword : H=aligned R 1 1 := by
    simpa only [hs.1,Nat.reduceAdd,Nat.reduceDiv,hTailEq] using hNword
  have hF3 : F=3::H := by simpa only [hs.2.2] using hFshape
  have hr : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hmod : (3+exitCarry H.reverse 0)%10=3+exitCarry H.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hZmap : Z++[4]=paddedScan H 0 0 (3+exitCarry H.reverse 0) 2 := by
    simpa only [hs.2.2,Nat.reduceAdd,Nat.reduceDiv,hmod] using hcut
  exact ⟨hy10,R,H,hD11,hR,hRr,hHword,hH,hF3,hZmap⟩

#print axioms low_port_one_upper_twelve_source
#print axioms three_twelve_seventh_cut
end PhaseTwentyTwentyFourSixTenZeroThreeTwelveSeventhCut
end UniformCapLeftTailDynamics
