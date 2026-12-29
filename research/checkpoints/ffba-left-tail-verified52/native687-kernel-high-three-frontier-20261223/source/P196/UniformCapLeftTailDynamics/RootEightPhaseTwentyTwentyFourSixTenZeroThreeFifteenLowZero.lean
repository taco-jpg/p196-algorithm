import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenZeroThreeFifteenResidual

/-! SAME-word restriction in the thirteen-source row. The reverse-one
zero-pad image with inlet1 is incompatible with an aligned reverse-one
source. Applied to the retained residual, this fixes its next source cell0.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentyTwoAlignedNineReverseZeroSources
open PhaseTwentyTwentyFourSixTenZeroThreeFifteenResidual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourSixTenZeroThreeFifteenLowZero

private theorem aligned_reverse_one_head_le_seventeen
    (S L : List Nat) (hS : bounded S) (hSr : exitCarry S.reverse 1=1)
    (hLword : L=aligned S 0 1) : L.headD 0≤17 := by
  cases S with
  | nil =>
    have hLnil : L=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hLword
    simpa only [hLnil,List.headD_nil] using (Nat.zero_le 17)
  | cons b E =>
    have hb : b≤18 := hS b List.mem_cons_self
    have hE : bounded E := fun x hx => hS x (List.mem_cons_of_mem b hx)
    let q := exitCarry E.reverse 1
    have hq : q≤1 := exit_bound E.reverse 1 (by decide)
      (fun x hx => hE x (List.mem_reverse.mp hx))
    have hquot : (b+q)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using hSr
    have hcoefficient : (b+0)%10+(b+q)%10≤17 := by
      have hdiv : b/10=0 ∨ b/10=1 := by omega
      rcases hdiv with h0|h1 <;> omega
    have hhead : L.headD 0=(b+0)%10+(b+q)%10 := by
      simp only [hLword,aligned_cons,List.headD_cons,q]
    simpa only [hhead] using hcoefficient

theorem aligned_reverse_one_zero_inlet_one_impossible
    (S L G : List Nat) (hS : bounded S) (hL : bounded L) (hG : bounded G)
    (hSr : exitCarry S.reverse 1=1) (hLr : exitCarry L.reverse 1=1)
    (hGr : exitCarry G.reverse 1=1) (hLword : L=aligned S 0 1)
    (hmap : G=paddedScan L 1 1 0 4) : False := by
  have hUpper := aligned_reverse_one_head_le_seventeen S L hS hSr hLword
  cases L with
  | nil =>
    have hGfive : G=[5] := by
      simpa only [paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd,Nat.add_zero]
        using hmap
    have hbad : (0:Nat)=1 := by
      simpa only [hGfive,List.reverse_cons,List.reverse_nil,List.nil_append,
        exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hGr
    exact (by decide : (0:Nat)≠1) hbad
  | cons a A =>
    have ha : a≤17 := by simpa only [List.headD_cons] using hUpper
    have hA : bounded A := fun x hx => hL x (List.mem_cons_of_mem a hx)
    let r := exitCarry A.reverse 1
    have hr : r≤1 := exit_bound A.reverse 1 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    let H := paddedScan A ((a+1)/10) 1 ((a+r)%10) 4
    have hGshape : G=(a+1)%10::H := by
      have hh := hmap
      rw [padded_scan_cons] at hh
      simpa only [Nat.add_zero,r,H] using hh
    have hH : bounded H := by
      intro x hx
      apply hG x
      rw [hGshape]
      exact List.mem_cons_of_mem _ hx
    let q := exitCarry H.reverse 1
    have hq : q≤1 := exit_bound H.reverse 1 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
    have hsource : (a+r)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,r] using hLr
    have himage : ((a+1)%10+q)/10=1 := by
      simpa only [hGshape,List.reverse_cons,exit_append,exitCarry,q] using hGr
    have hdiv : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
    rcases hdiv with h0|h1 <;> omega

theorem thirteen_row_leading_zero
    (R J G : List Nat) (hR : bounded R) (hJ : bounded J) (hG : bounded G)
    (hRne : R≠[]) (hRr : exitCarry R.reverse 1=0)
    (hRf : exitCarry R 0=1) (hState : Terminal16State R 0)
    (hJword : J=aligned R 0 1) (hGr : exitCarry G.reverse 1=1)
    (hmap : 4::G=paddedScan J 1 1 (3+exitCarry J.reverse 1) 4) :
    ∃ S L, R=0::S ∧ bounded S ∧ bounded L ∧ S≠[] ∧
      exitCarry S.reverse 1=0 ∧ exitCarry S 0=1 ∧ Terminal16State S 0 ∧
      J=0::L ∧ L=aligned S 0 1 ∧
      G=paddedScan L 0 1 (exitCarry L.reverse 1) 4 := by
  obtain ⟨b,S,t,L,q,hRshape,hb,hS,hqword,hq,htWord,hJshape,ht,hL,hLword⟩ :=
    aligned_first_cell R J 0 hR hJ hJword hRne
  have hquot : (b+q)/10=0 := by
    simpa only [hRshape,List.reverse_cons,exit_append,exitCarry,←hqword] using hRr
  let r := exitCarry L.reverse 1
  have hr : r≤1 := exit_bound L.reverse 1 (by decide)
    (fun x hx => hL x (List.mem_reverse.mp hx))
  have hcells : 4::G=((t+1)%10+(3+(t+r)/10))::
      paddedScan L ((t+1)/10) 1 ((t+r)%10) 4 := by
    have hh := hmap
    rw [hJshape,padded_scan_cons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,r] using hh
  have hhead : 4=(t+1)%10+(3+(t+r)/10) := (List.cons.inj hcells).1
  have hcut : G=paddedScan L ((t+1)/10) 1 ((t+r)%10) 4 := (List.cons.inj hcells).2
  have htRows : t=0 ∨ (t=9 ∧ r=1) := by
    have hleft : (t+1)/10=0 ∨ (t+1)/10=1 := by omega
    have hright : (t+r)/10=0 ∨ (t+r)/10=1 := by omega
    rcases hleft with hl0|hl1 <;> rcases hright with hr0|hr1 <;> omega
  rcases htRows with ht0|⟨ht9,hr1⟩
  · have hsource := nonnine_cell_unique b 0 0 q 0 hb (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using htWord.symm.trans ht0)
      (by rw [←htWord,ht0]; decide)
    have hR0 : R=0::S := by simpa only [hsource.1] using hRshape
    have hSr : exitCarry S.reverse 1=0 := hqword.symm.trans hsource.2
    have hSf : exitCarry S 0=1 := by
      simpa only [hR0,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hRf
    have hSne : S≠[] := by
      intro hn
      have hbad : (0:Nat)=1 := by simpa only [hn,exitCarry] using hSf
      exact (by decide : (0:Nat)≠1) hbad
    have hStateS : Terminal16State S 0 := by
      have hh := terminal16_normal_step S 0 0
        (by simpa only [hR0] using hState) (by decide) (by decide)
      simpa only [Nat.reduceSub] using hh
    have hJ0 : J=0::L := by simpa only [ht0] using hJshape
    have hLword' : L=aligned S 0 1 := by
      simpa only [hsource.1,Nat.reduceAdd,Nat.reduceDiv] using hLword
    have hmod : r%10=r := Nat.mod_eq_of_lt (by omega)
    have hGmap : G=paddedScan L 0 1 (exitCarry L.reverse 1) 4 := by
      simpa only [ht0,Nat.reduceAdd,Nat.reduceDiv,Nat.zero_add,hmod,r] using hcut
    exact ⟨S,L,hR0,hS,hL,hSne,hSr,hSf,hStateS,hJ0,hLword',hGmap⟩
  · have hJ9 : J=9::L := by simpa only [ht9] using hJshape
    obtain ⟨_,_,x,S0,hRshape0,hS0,hx,hLword0,hNeutralRows⟩ :=
      aligned_nine_reverse_zero_sources R L 0 hR (by decide) hRr
        (hJword.symm.trans hJ9)
    have hSource : x=4 ∧ exitCarry S0.reverse 1=1 := by
      rcases hNeutralRows with h0|h1
      · exact h0.2
      · exact False.elim ((by decide : (0:Nat)≠1) h1.1)
    have hLword' : L=aligned S0 0 1 := by
      simpa only [hSource.1,Nat.reduceAdd,Nat.reduceDiv] using hLword0
    have hGmap : G=paddedScan L 1 1 0 4 := by
      simpa only [ht9,hr1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hcut
    exact False.elim (aligned_reverse_one_zero_inlet_one_impossible
      S0 L G hS0 hL hG hSource.2 hr1 hGr hLword' hGmap)

#print axioms aligned_reverse_one_head_le_seventeen
#print axioms aligned_reverse_one_zero_inlet_one_impossible
#print axioms thirteen_row_leading_zero
end PhaseTwentyTwentyFourSixTenZeroThreeFifteenLowZero
end UniformCapLeftTailDynamics
