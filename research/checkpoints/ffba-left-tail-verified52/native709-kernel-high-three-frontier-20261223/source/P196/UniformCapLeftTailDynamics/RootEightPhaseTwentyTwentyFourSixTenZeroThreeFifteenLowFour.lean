import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenZeroThreeFifteenLowZero

/-! The retained aligned reverse-zero port constrains the SAME image word.
It excludes the state9 source arm and fixes the low residual's source4.
All complete terminal maps remain available. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentyTwoAlignedNineReverseZeroSources
open PhaseTwentyTwentyFourSixTenZeroThreeFifteenLowZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourSixTenZeroThreeFifteenLowFour

theorem reverse_one_aligned_reverse_zero_head_bound
    (G P : List Nat) (hG : bounded G)
    (hGr : exitCarry G.reverse 1=1) (hPword : P=aligned G 0 1)
    (hPr : exitCarry P.reverse 0=0) : G.headD 0≤14 := by
  cases G with
  | nil =>
    change 0≤14
    exact Nat.zero_le 14
  | cons g E =>
    have hg : g≤18 := hG g List.mem_cons_self
    have hE : bounded E := fun x hx => hG x (List.mem_cons_of_mem g hx)
    let q := exitCarry E.reverse 1
    have hq : q≤1 := exit_bound E.reverse 1 (by decide)
      (fun x hx => hE x (List.mem_reverse.mp hx))
    have hsource : (g+q)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hGr
    let I := aligned E (g/10) 1
    have hPshape : P=(g%10+(g+q)%10)::I := by
      simpa only [aligned_cons,Nat.add_zero,q,I] using hPword
    have himage : (g%10+(g+q)%10+exitCarry I.reverse 0)/10=0 := by
      simpa only [hPshape,List.reverse_cons,exit_append,exitCarry] using hPr
    change g≤14
    have hd : g/10=0 ∨ g/10=1 := by omega
    rcases hd with h0|h1 <;> omega

theorem state_nine_shifted_image_impossible
    (T N H P : List Nat) (hT : bounded T) (hN : bounded N) (hH : bounded H)
    (hTr : exitCarry T.reverse 1=0) (hState : Terminal16State T 9)
    (hNword : N=aligned T 0 1)
    (hHmap : H=paddedScan N 1 1 (8+exitCarry N.reverse 1) 4)
    (hHr : exitCarry H.reverse 1=1) (hPword : P=aligned H 0 1)
    (hPr : exitCarry P.reverse 0=0) : False := by
  have hTne : T≠[] := by
    intro hn
    have hbad : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using hTr
    exact (by decide : (1:Nat)≠0) hbad
  obtain ⟨t,U,a,J,q,hTshape,ht,hU,hqword,hq,haWord,hNshape,ha,hJ,hJword⟩ :=
    aligned_first_cell T N 0 hT hN hNword hTne
  have ht8 : 8≤t := by
    have hh := (terminal16_head_bounds T 9 hState).1
    simp only [hTshape,List.cons_append,List.headD_cons] at hh
    omega
  have hquot : (t+q)/10=0 := by
    simpa only [hTshape,List.reverse_cons,exit_append,exitCarry,←hqword] using hTr
  have htMod : t%10=t := Nat.mod_eq_of_lt (by omega)
  have hqMod : (t+q)%10=t+q := Nat.mod_eq_of_lt (by omega)
  have ha16 : 16≤a := by
    simp only [Nat.add_zero,htMod,hqMod] at haWord
    omega
  let r := exitCarry J.reverse 1
  have hr : r≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hhead : H.headD 0=(a+1)%10+(8+(a+r)/10) := by
    have hh := hHmap
    rw [hNshape,padded_scan_cons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,List.headD_cons,r]
      using congrArg (fun L : List Nat => L.headD 0) hh
  have hUpper := reverse_one_aligned_reverse_zero_head_bound H P hH hHr hPword hPr
  rw [hhead] at hUpper
  have hf : (a+1)/10=1 := by omega
  have hb : (a+r)/10=1 := by omega
  omega

theorem low_zero_source_four
    (S L G P : List Nat) (hS : bounded S) (hL : bounded L) (hG : bounded G)
    (hSr : exitCarry S.reverse 1=0) (hSf : exitCarry S 0=1)
    (hState : Terminal16State S 0) (hLword : L=aligned S 0 1)
    (hGmap : G=paddedScan L 0 1 (exitCarry L.reverse 1) 4)
    (hGr : exitCarry G.reverse 1=1) (hPword : P=aligned G 0 1)
    (hPr : exitCarry P.reverse 0=0) :
    ∃ T N H, bounded T ∧ bounded N ∧ bounded H ∧ T≠[] ∧
      S=4::T ∧ exitCarry T.reverse 1=1 ∧ exitCarry T 0=1 ∧
      Terminal16State T 4 ∧ N=aligned T 0 1 ∧ L=9::N ∧
      G=(9+exitCarry N.reverse 1)::H ∧
      H=paddedScan N 0 1 ((9+exitCarry N.reverse 1)%10) 4 := by
  have hSne : S≠[] := by
    intro hn
    have hbad : (1:Nat)=0 := by simpa only [hn,List.reverse_nil,exitCarry] using hSr
    exact (by decide : (1:Nat)≠0) hbad
  obtain ⟨s,T,a,N,q,hSshape,hs,hT,hqword,hq,haWord,hLshape,ha,hN,hNword⟩ :=
    aligned_first_cell S L 0 hS hL hLword hSne
  have hquot : (s+q)/10=0 := by
    simpa only [hSshape,List.reverse_cons,exit_append,exitCarry,←hqword] using hSr
  let r := exitCarry N.reverse 1
  have hr : r≤1 := exit_bound N.reverse 1 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  let H := paddedScan N (a/10) 1 ((a+r)%10) 4
  have hGshape : G=(a%10+(a+r)/10)::H := by
    have hh := hGmap
    rw [hLshape,padded_scan_cons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,Nat.add_zero,r,H] using hh
  have hH : bounded H := by
    intro x hx
    apply hG x
    rw [hGshape]
    exact List.mem_cons_of_mem _ hx
  let e := exitCarry H.reverse 1
  have he : e≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hGexit : (a%10+(a+r)/10+e)/10=1 := by
    simpa only [hGshape,List.reverse_cons,exit_append,exitCarry,e] using hGr
  have haRows : a=9 ∨ a=18 := by
    have hb : a/10=0 ∨ a/10=1 := by omega
    rcases hb with h0|h1 <;> omega
  rcases haRows with ha9|ha18
  · have hL9 : L=9::N := by simpa only [ha9] using hLshape
    obtain ⟨_,_,x,T0,hSshape0,hT0,hx,hNword0,hNeutralRows⟩ :=
      aligned_nine_reverse_zero_sources S N 0 hS (by decide) hSr
        (hLword.symm.trans hL9)
    have hsource : x=4 ∧ exitCarry T0.reverse 1=1 := by
      rcases hNeutralRows with h0|h1
      · exact h0.2
      · exact False.elim ((by decide : (0:Nat)≠1) h1.1)
    have hS4 : S=4::T0 := by simpa only [hsource.1] using hSshape0
    have hTf : exitCarry T0 0=1 := by
      simpa only [hS4,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hSf
    have hTne : T0≠[] := by
      intro hn
      have hbad : (0:Nat)=1 := by simpa only [hn,exitCarry] using hTf
      exact (by decide : (0:Nat)≠1) hbad
    have hStateT : Terminal16State T0 4 := by
      have hh := terminal16_normal_step T0 0 4
        (by simpa only [hS4] using hState) (by decide) (by decide)
      simpa only [Nat.reduceSub] using hh
    have hNword' : N=aligned T0 0 1 := by
      simpa only [hsource.1,Nat.reduceAdd,Nat.reduceDiv] using hNword0
    have hdiv : (9+r)/10=r := by omega
    have hGword : G=(9+exitCarry N.reverse 1)::H := by
      simpa only [ha9,Nat.reduceMod,hdiv,r] using hGshape
    have hHword : H=paddedScan N 0 1 ((9+exitCarry N.reverse 1)%10) 4 := by
      simp only [H,ha9,Nat.reduceDiv,r]
    exact ⟨T0,N,H,hT0,hN,hH,hTne,hS4,hsource.2,hTf,hStateT,hNword',hL9,hGword,hHword⟩
  · have hsource := nonnine_cell_unique s 9 0 q 0 hs (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using haWord.symm.trans ha18)
      (by rw [←haWord,ha18]; decide)
    have hS9 : S=9::T := by simpa only [hsource.1] using hSshape
    have hTr : exitCarry T.reverse 1=0 := hqword.symm.trans hsource.2
    have hStateT : Terminal16State T 9 := by
      have hh := terminal16_normal_step T 0 9
        (by simpa only [hS9] using hState) (by decide) (by decide)
      simpa only [Nat.reduceSub] using hh
    have hNword' : N=aligned T 0 1 := by
      simpa only [hsource.1,Nat.reduceAdd,Nat.reduceDiv] using hNword
    have hdiv : (18+r)/10=1 := by omega
    have hmod : (18+r)%10=8+r := by omega
    have hG9 : G=9::H := by
      simpa only [ha18,Nat.reduceMod,hdiv,Nat.reduceAdd] using hGshape
    have hHword : H=paddedScan N 1 1 (8+exitCarry N.reverse 1) 4 := by
      simp only [H,ha18,Nat.reduceDiv,hmod,r]
    have hHr : exitCarry H.reverse 1=1 := by
      have hh : (9+e)/10=1 := by
        simpa only [hG9,List.reverse_cons,exit_append,exitCarry,e] using hGr
      have he1 : e=1 := by omega
      exact he1
    let I := aligned H 0 1
    have hP9 : P=9::I := by
      simpa only [hG9,aligned_cons,hHr,Nat.add_zero,Nat.reduceAdd,
        Nat.reduceMod,Nat.reduceDiv,I] using hPword
    have hIrQuot : (9+exitCarry I.reverse 0)/10=0 := by
      simpa only [hP9,List.reverse_cons,exit_append,exitCarry] using hPr
    have hIr : exitCarry I.reverse 0=0 := by omega
    exact False.elim (state_nine_shifted_image_impossible T N H I hT hN hH
      hTr hStateT hNword' hHword hHr rfl hIr)

#print axioms reverse_one_aligned_reverse_zero_head_bound
#print axioms state_nine_shifted_image_impossible
#print axioms low_zero_source_four
end PhaseTwentyTwentyFourSixTenZeroThreeFifteenLowFour
end UniformCapLeftTailDynamics
