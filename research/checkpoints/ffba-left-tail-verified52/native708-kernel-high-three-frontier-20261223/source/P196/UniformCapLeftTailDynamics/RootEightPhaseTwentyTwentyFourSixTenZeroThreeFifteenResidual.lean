import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenZeroThreeSixteenSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourSevenPairsSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoAlignedNineReverseZeroSources

/-! SAME u3/K16 pair15,7 residuals. The shared pair theorem fixes the
whole F=17::9::P word; both original source rows remain coupled to it.
The neutral9 cases reuse the accepted neutral-cell grammar.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentyFourSevenNextTenFifteenSources
open PhaseTwentyTwentyFourSixTenZeroThreeSixteenSources
open PhaseTwentyFourSevenPairsSources
open PhaseTwentyTwoAlignedNineReverseZeroSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourSixTenZeroThreeFifteenResidual

private theorem aligned_seventeen_cut
    (D F H : List Nat) (r : Nat)
    (hD : bounded D) (hF : bounded F) (hDne : D≠[]) (hr : r≤1)
    (hDr : exitCarry D.reverse 1=r)
    (hFword : F=aligned D 1 1) (h17 : F=17::H) :
    ∃ E, D=(8+10*r)::E ∧ bounded E ∧ exitCarry E.reverse 1=0 ∧
      bounded H ∧ H=aligned E r 1 := by
  obtain ⟨d,E,a,Z,q,hDshape,hd,hE,hqword,hq,haWord,hFshape,ha,hZ,hZword⟩ :=
    aligned_first_cell D F 1 hD hF hFword hDne
  have hc := List.cons.inj (hFshape.symm.trans h17)
  have ha17 : a=17 := hc.1
  have hTail : Z=H := hc.2
  have hquot : (d+q)/10=r := by
    simpa only [hDshape,List.reverse_cons,exit_append,exitCarry,←hqword] using hDr
  have hCanonBound : 8+10*r≤18 := by omega
  have hCanonQuot : (8+10*r+0)/10=r := by omega
  have hCanonCarry : (8+10*r+1)/10=r := by omega
  have hCanonCoeff : (8+10*r+1)%10+(8+10*r+0)%10=17 := by
    have hb : r=0 ∨ r=1 := by omega
    rcases hb with h0|h1
    · simp only [h0,Nat.mul_zero,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd]
    · simp only [h1,Nat.mul_one,Nat.reduceAdd,Nat.reduceMod]
  have hCoeff : (d+1)%10+(d+q)%10=17 := haWord.symm.trans ha17
  have hsource := nonnine_cell_unique d (8+10*r) 1 q 0 hd hCanonBound
    (by decide) hq (by decide)
    (hquot.trans hCanonQuot.symm) (hCoeff.trans hCanonCoeff.symm)
    (by rw [hCoeff]; decide)
  have hcarry : (d+1)/10=r := by rw [hsource.1]; exact hCanonCarry
  have hEreverse : exitCarry E.reverse 1=0 := hqword.symm.trans hsource.2
  have hHword : H=aligned E r 1 := by
    simpa only [hcarry] using hTail.symm.trans hZword
  exact ⟨E,by simpa only [hsource.1] using hDshape,hE,hEreverse,
    by simpa only [hTail] using hZ,hHword⟩

theorem thirteen_row_fifteen_residual
    (A T D F W : List Nat)
    (hA : bounded A) (hT : bounded T) (hD : bounded D) (hF : bounded F)
    (hAne : A≠[]) (hDne : D≠[]) (hAr : exitCarry A.reverse 1=0)
    (hAf : exitCarry A 1=1) (hState : Terminal16State A 6)
    (hTword : T=aligned A 1 1) (hDr : exitCarry D.reverse 1=0)
    (hFword : F=aligned D 1 1)
    (hDmap : D=paddedScan T 0 1 (4+exitCarry T.reverse 1) 4)
    (hPair : (15::7::W)++[4]=paddedScan F 0 0 (7+exitCarry F.reverse 0) 2) :
    ∃ R J G P, bounded R ∧ bounded J ∧ bounded G ∧ bounded P ∧ R≠[] ∧
      A=6::R ∧ T=13::J ∧ D=8::4::G ∧ F=17::9::P ∧
      exitCarry R.reverse 1=0 ∧ exitCarry R 0=1 ∧ Terminal16State R 0 ∧
      J=aligned R 0 1 ∧ exitCarry G.reverse 1=1 ∧ P=aligned G 0 1 ∧
      exitCarry P.reverse 0=0 ∧
      4::G=paddedScan J 1 1 (3+exitCarry J.reverse 1) 4 ∧
      W++[4]=paddedScan P 1 0 9 2 := by
  obtain ⟨_,P,hP,hF17,hPr,hWmap⟩ :=
    phase24_fifteen_seven_complete_sources F W 0 hF (by decide) hPair
  obtain ⟨D1,hD8,hD1,hD1r,hNine,hNineWord⟩ :=
    aligned_seventeen_cut D F (9::P) 0 hD hF hDne (by decide) hDr hFword hF17
  have hD8' : D=8::D1 := by simpa only [Nat.mul_zero,Nat.add_zero] using hD8
  obtain ⟨a,R,t,J,q,hAshape,ha,hR,hqword,hq,htWord,hTshape,ht,hJ,hJword⟩ :=
    aligned_first_cell A T 1 hA hT hTword hAne
  have hquot : (a+q)/10=0 := by
    simpa only [hAshape,List.reverse_cons,exit_append,exitCarry,←hqword] using hAr
  have ha5 : 5≤a := by
    have hh := (terminal16_head_bounds A 6 hState).1
    simp only [hAshape,List.cons_append,List.headD_cons] at hh
    omega
  let r := exitCarry J.reverse 1
  have hr : r≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hcells : 8::D1=(t%10+(4+(t+r)/10))::
      paddedScan J (t/10) 1 ((t+r)%10) 4 := by
    have hh := hDmap
    rw [hD8',hTshape,padded_scan_cons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,Nat.add_zero,r] using hh
  have hhead : 8=t%10+(4+(t+r)/10) := (List.cons.inj hcells).1
  have hcut : D1=paddedScan J (t/10) 1 ((t+r)%10) 4 := (List.cons.inj hcells).2
  have heven := even_source_state_choices t r 0 4 ht hr (by decide)
    (Or.inr (Or.inl rfl)) (by omega)
  have htRows : t=4 ∨ t=13 := by simpa only [Nat.reduceAdd] using heven.1
  have ht13 : t=13 := by
    rcases htRows with ht4|ht13
    · have hn : (a+1)%10+(a+q)%10≠9 := by rw [←htWord,ht4]; decide
      have hh := nonnine_cell_unique a 1 1 q 1 ha (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
        (by simpa only [Nat.reduceAdd,Nat.reduceMod] using htWord.symm.trans ht4) hn
      omega
    · exact ht13
  have hsource := nonnine_cell_unique a 6 1 q 0 ha (by decide) (by decide) hq
    (by decide)
    (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
    (by simpa only [Nat.reduceAdd,Nat.reduceMod] using htWord.symm.trans ht13)
    (by rw [←htWord,ht13]; decide)
  have hA6 : A=6::R := by simpa only [hsource.1] using hAshape
  have hRr : exitCarry R.reverse 1=0 := hqword.symm.trans hsource.2
  have hRf : exitCarry R 0=1 := by
    simpa only [hA6,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hAf
  have hRne : R≠[] := by
    intro hn
    have hbad : (0:Nat)=1 := by simpa only [hn,exitCarry] using hRf
    exact (by decide : (0:Nat)≠1) hbad
  have hStateR : Terminal16State R 0 := by
    have hh := terminal16_normal_step R 6 6
      (by simpa only [hA6] using hState) (by decide) (by decide)
    simpa only [Nat.reduceSub] using hh
  have hJword' : J=aligned R 0 1 := by
    simpa only [hsource.1,Nat.reduceAdd,Nat.reduceDiv] using hJword
  have hT13 : T=13::J := by simpa only [ht13] using hTshape
  have hmod : (13+r)%10=3+r := by omega
  have hD1map : D1=paddedScan J 1 1 (3+exitCarry J.reverse 1) 4 := by
    simpa only [ht13,Nat.reduceDiv,hmod,r] using hcut
  obtain ⟨_,_,g,G,hD1shape,hG,hg,hPword0,hNeutralRows⟩ :=
    aligned_nine_reverse_zero_sources D1 P 0 hD1 (by decide) hD1r hNineWord.symm
  have hNeutral : g=4 ∧ exitCarry G.reverse 1=1 := by
    rcases hNeutralRows with h0|h1
    · exact h0.2
    · exact False.elim ((by decide : (0:Nat)≠1) h1.1)
  have hD14 : D1=4::G := by simpa only [hNeutral.1] using hD1shape
  have hGr : exitCarry G.reverse 1=1 := hNeutral.2
  have hPword : P=aligned G 0 1 := by
    simpa only [hNeutral.1,Nat.reduceAdd,Nat.reduceDiv] using hPword0
  exact ⟨R,J,G,P,hR,hJ,hG,hP,hRne,hA6,hT13,
    by simpa only [hD14] using hD8',hF17,hRr,hRf,hStateR,hJword',hGr,hPword,hPr,
    by simpa only [hD14] using hD1map,hWmap⟩

theorem seventeen_row_fifteen_residual
    (A T D F W : List Nat)
    (hA : bounded A) (hT : bounded T) (hD : bounded D) (hF : bounded F)
    (hAne : A≠[]) (hDne : D≠[]) (hAr : exitCarry A.reverse 1=0)
    (hAf : exitCarry A 1=1) (hState : Terminal16State A 8)
    (hTword : T=aligned A 1 1) (hDr : exitCarry D.reverse 1=1)
    (hFword : F=aligned D 1 1)
    (hDmap : D=paddedScan T 0 1 (8+exitCarry T.reverse 1) 4)
    (hPair : (15::7::W)++[4]=paddedScan F 1 0 (6+exitCarry F.reverse 0) 2) :
    ∃ R J G P, bounded R ∧ bounded J ∧ bounded G ∧ bounded P ∧ R≠[] ∧
      A=9::R ∧ T=9::J ∧ F=17::9::P ∧
      exitCarry R.reverse 1=0 ∧ exitCarry R 1=1 ∧ Terminal16State R 1 ∧
      J=aligned R 1 1 ∧ exitCarry J.reverse 1=1 ∧
      exitCarry G.reverse 1=0 ∧ exitCarry P.reverse 0=0 ∧
      W++[4]=paddedScan P 1 0 9 2 ∧
      ((D=18::4::G ∧ P=aligned G 0 1 ∧ 4::G=paddedScan J 0 1 0 4) ∨
       (D=18::9::G ∧ P=aligned G 1 1 ∧ 9::G=paddedScan J 0 1 0 4)) := by
  have hPair' : (15::7::W)++[4]=paddedScan F 1 0 (7-1+exitCarry F.reverse 0) 2 := by
    simpa only [Nat.reduceSub] using hPair
  obtain ⟨_,P,hP,hF17,hPr,hWmap⟩ :=
    phase24_fifteen_seven_complete_sources F W 1 hF (by decide) hPair'
  obtain ⟨D1,hD18,hD1,hD1r,hNine,hNineWord⟩ :=
    aligned_seventeen_cut D F (9::P) 1 hD hF hDne (by decide) hDr hFword hF17
  have hD18' : D=18::D1 := by simpa only [Nat.mul_one,Nat.reduceAdd] using hD18
  obtain ⟨a,R,t,J,q,hAshape,ha,hR,hqword,hq,htWord,hTshape,ht,hJ,hJword⟩ :=
    aligned_first_cell A T 1 hA hT hTword hAne
  have hquot : (a+q)/10=0 := by
    simpa only [hAshape,List.reverse_cons,exit_append,exitCarry,←hqword] using hAr
  have ha7 : 7≤a := by
    have hh := (terminal16_head_bounds A 8 hState).1
    simp only [hAshape,List.cons_append,List.headD_cons] at hh
    omega
  let r := exitCarry J.reverse 1
  have hr : r≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hcells : 18::D1=(t%10+(8+(t+r)/10))::
      paddedScan J (t/10) 1 ((t+r)%10) 4 := by
    have hh := hDmap
    rw [hD18',hTshape,padded_scan_cons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,Nat.add_zero,r] using hh
  have hhead : 18=t%10+(8+(t+r)/10) := (List.cons.inj hcells).1
  have hcut : D1=paddedScan J (t/10) 1 ((t+r)%10) 4 := (List.cons.inj hcells).2
  have hexcess := seven_pairs_excess_cell t 0 r (8+(t+r)/10) 8 ht
    (by decide) hr (by omega)
    (by simpa only [Nat.add_zero,Nat.reduceAdd] using hhead.symm)
  have ht9 : t=9 := hexcess.1
  have hr1 : r=1 := hexcess.2.2
  have hT9 : T=9::J := by simpa only [ht9] using hTshape
  obtain ⟨_,_,a0,R0,hAshape0,hR0,ha0,hJword0,hNeutralRowsA⟩ :=
    aligned_nine_reverse_zero_sources A J 1 hA (by decide) hAr
      (hTword.symm.trans hT9)
  have hSame := List.cons.inj (hAshape.symm.trans hAshape0)
  have hRowsA : (a=4 ∨ a=9) ∧ exitCarry R.reverse 1=0 := by
    rcases hNeutralRowsA with h0|h1
    · exact False.elim ((by decide : (1:Nat)≠0) h0.1)
    · simpa only [hSame.1,hSame.2] using h1.2
  have ha9 : a=9 := by rcases hRowsA.1 with h4|h9 <;> omega
  have hA9 : A=9::R := by simpa only [ha9] using hAshape
  have hRr : exitCarry R.reverse 1=0 := hRowsA.2
  have hRf : exitCarry R 1=1 := by
    simpa only [hA9,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hAf
  have hRne : R≠[] := by
    intro hn
    have hbad : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using hRr
    exact (by decide : (1:Nat)≠0) hbad
  have hStateR : Terminal16State R 1 := by
    have hh := terminal16_normal_step R 8 9
      (by simpa only [hA9] using hState) (by decide) (by decide)
    simpa only [Nat.reduceSub] using hh
  have hJword' : J=aligned R 1 1 := by
    simpa only [ha9,Nat.reduceAdd,Nat.reduceDiv] using hJword
  have hJr : exitCarry J.reverse 1=1 := hr1
  have hD1map : D1=paddedScan J 0 1 0 4 := by
    simpa only [ht9,hr1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hcut
  obtain ⟨_,_,g,G,hD1shape,hG,hg,hPword0,hNeutralRowsG⟩ :=
    aligned_nine_reverse_zero_sources D1 P 1 hD1 (by decide) hD1r hNineWord.symm
  have hneutralG : (g=4 ∨ g=9) ∧ exitCarry G.reverse 1=0 := by
    rcases hNeutralRowsG with h0|h1
    · exact False.elim ((by decide : (1:Nat)≠0) h0.1)
    · exact h1.2
  have hGr : exitCarry G.reverse 1=0 := hneutralG.2
  have hRows :
      (D=18::4::G ∧ P=aligned G 0 1 ∧ 4::G=paddedScan J 0 1 0 4) ∨
      (D=18::9::G ∧ P=aligned G 1 1 ∧ 9::G=paddedScan J 0 1 0 4) := by
    rcases hneutralG.1 with hg4|hg9
    · have hD14 : D1=4::G := by simpa only [hg4] using hD1shape
      have hPword : P=aligned G 0 1 := by
        simpa only [hg4,Nat.reduceAdd,Nat.reduceDiv] using hPword0
      exact Or.inl ⟨by simpa only [hD14] using hD18',hPword,
        by simpa only [hD14] using hD1map⟩
    · have hD19 : D1=9::G := by simpa only [hg9] using hD1shape
      have hPword : P=aligned G 1 1 := by
        simpa only [hg9,Nat.reduceAdd,Nat.reduceDiv] using hPword0
      exact Or.inr ⟨by simpa only [hD19] using hD18',hPword,
        by simpa only [hD19] using hD1map⟩
  exact ⟨R,J,G,P,hR,hJ,hG,hP,hRne,hA9,hT9,hF17,hRr,hRf,hStateR,hJword',
    hJr,hGr,hPr,hWmap,hRows⟩

#print axioms aligned_seventeen_cut
#print axioms thirteen_row_fifteen_residual
#print axioms seventeen_row_fifteen_residual
end PhaseTwentyTwentyFourSixTenZeroThreeFifteenResidual
end UniformCapLeftTailDynamics
