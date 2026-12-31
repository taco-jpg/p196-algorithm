import P196.Actual196TwoFourteenOuterOneZeroAncestry
import P196.Actual196FiveFamilyFinalFBalances
import P196.Agent104P620Witness.ActualPrefix

/-! SOURCE_ONLY_UNCOMPILED. Accepted OneZero ancestry fixes b=c=0.
The SAME last two maps force [12,18,7,1,0]. The SAME supplied SevenStepFrame
then produces fourth coefficient 15 after three maps but requires 16.
No terminal-fifth restriction, new inverse search, or new axiom is used. -/
namespace P196.Actual196NongrowthAdjacency.OneZeroFifthExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FiveFamilyFinalF Actual196TwoFourteenOuterOneZero
open Actual196TwoFourteenOuterAncestry Actual196TwoFourteenOuterDescent
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem extend_four
    (q : Nat → Nat) (a b c u : Nat)
    (word : wordPrefix q 4=[a,b,c,u]) :
    wordPrefix q 5=[a,b,c,u,q 4] := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) word
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) word
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) word
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) word
  change q 0=a at h0
  change q 1=b at h1
  change q 2=c at h2
  change q 3=u at h3
  change [q 0,q 1,q 2,q 3,q 4]=[a,b,c,u,q 4]
  rw [h0,h1,h2,h3]

private def TwoStepTest (X a b : Nat) : Prop :=
  let e := forwardPrefix [15,3,0,9,X] a
  let d := forwardPrefix e b
  e.take 4=[6,9,3,10] ∧ d.take 4=[12,18,7,1]

private theorem two_step_fifth_zero :
    ∀ (X : Fin 19) (a b : Fin 2),
      TwoStepTest X.val a.val b.val →
      (forwardPrefix (forwardPrefix [15,3,0,9,X.val] a.val) b.val).getD 4 0=0 := by
  unfold TwoStepTest
  decide

private theorem zero_fifth_three_images :
    ∀ (a b c : Fin 2),
      (forwardPrefix
        (forwardPrefix (forwardPrefix [12,18,7,1,0] a.val) b.val) c.val).getD 3 0=15 := by
  decide

theorem fixed_source_ancestry_fifth_zero
    (t L b c : Nat) (d : Nat → Nat)
    (history : TwelveEighteenFixedSourceAncestryHistory t L b c d) :
    TwelveEighteenFixedSourceAncestryHistory t L b c d ∧ columnSum d L 4=0 := by
  have original := history
  obtain ⟨word,_bBit,_cBit,_corr,bZero,cZero,wide,
    e,K,eCan,eJoin,_eWidth,eMap,_eMode,eWord,_ePorts,
    f,M,fCan,fJoin,fWide,_fWidth,fMap,_fMode,
    a,v,w,n,_fPorts,_fCases,_center,_aZero,_vZero,_wOne,_nOne,
    fWord,_fLow,_rest⟩ := history
  have dWord : wordPrefix (columnSum d L) 4=[12,18,7,1] := by
    simpa only [bZero,cZero,Nat.mul_zero,Nat.add_zero] using word
  have eWord' : wordPrefix (columnSum e K) 4=[6,9,3,10] := by
    simpa only [bZero,cZero,Nat.mul_zero,Nat.add_zero,Nat.sub_zero] using eWord
  have eAd := canonical_admissible _ _ _ eCan
  have fAd := canonical_admissible _ _ _ fCan
  have eForward := (actual_forwardPrefix (columnSum e K) K 5 eAd (by omega)).trans
    (image_five (columnSum e K) K L d (by omega) eMap)
  have fForward := (actual_forwardPrefix (columnSum f M) M 5 fAd (by omega)).trans
    (image_five (columnSum f M) M K e (by omega) fMap)
  have eBit : DecimalDigits.carry (columnSum e K) (K-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum e K) K eAd.2.2.1
      (K-5) (by omega)
    omega
  have fBit : DecimalDigits.carry (columnSum f M) (M-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum f M) M fAd.2.2.1
      (M-5) (by omega)
    omega
  have fifthBound : columnSum f M 4<19 := by
    have bound := fAd.2.2.1 4 (by omega)
    omega
  have test : TwoStepTest (columnSum f M 4)
      (DecimalDigits.carry (columnSum f M) (M-5))
      (DecimalDigits.carry (columnSum e K) (K-5)) := by
    unfold TwoStepTest
    dsimp only
    rw [← extend_four (columnSum f M) 15 3 0 9 fWord,fForward,eForward]
    change wordPrefix (columnSum e K) 4=[6,9,3,10] ∧
      wordPrefix (columnSum d L) 4=[12,18,7,1]
    exact ⟨eWord',dWord⟩
  have zero := two_step_fifth_zero ⟨columnSum f M 4,fifthBound⟩
    ⟨DecimalDigits.carry (columnSum f M) (M-5),fBit⟩
    ⟨DecimalDigits.carry (columnSum e K) (K-5),eBit⟩ test
  dsimp only at zero
  rw [← extend_four (columnSum f M) 15 3 0 9 fWord,fForward,eForward] at zero
  change columnSum d L 4=0 at zero
  exact ⟨original,zero⟩

theorem actual_twelve_eighteen_seven_plus_fifth_zero
    (t L b c : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hb : b<2) (hc : c<2)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[12,18,7+9*b,1+9*c]) :
    b=0 ∧ c=0 ∧ wordPrefix (columnSum d L) 5=[12,18,7,1,0] := by
  have parent := actual_twelve_eighteen_fixed_source_ancestry_history
    t L b c d hL hb hc can word
  have zero := (fixed_source_ancestry_fifth_zero t L b c d parent).2
  obtain ⟨_word,_bBit,_cBit,_corr,bZero,cZero,_wide,_rest⟩ := parent
  have four : wordPrefix (columnSum d L) 4=[12,18,7,1] := by
    simpa only [bZero,cZero,Nat.mul_zero,Nat.add_zero] using word
  refine ⟨bZero,cZero,?_⟩
  simpa only [zero] using extend_four (columnSum d L) 12 18 7 1 four

theorem seven_step_one_zero_impossible
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (hpone : p=1) (hzzero : z=0) (hrone : r=1) : False := by
  obtain ⟨_aOne,_bc,wide,_join,e7Can,_ports,_low,corr⟩ :=
    seven_step_one_zero_correlation t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history hpone hzzero hrone
  obtain ⟨word7,bBit,cBit,_cb,_bound,_rest⟩ := corr
  have full7 := (actual_twelve_eighteen_seven_plus_fifth_zero
    (t-7) J7 b c e7 (by omega) bBit cBit e7Can word7).2.2
  obtain ⟨_word,_wide,_hs1,_hs2,_hs3,hs4,hs5,hs6,hs7⟩ := history
  obtain ⟨_step4,_join4,wide4,_ports4,_carry4,word4,_small46,_small47,_small4⟩ := hs4
  obtain ⟨step5,_join5,wide5,_word5,_ports5⟩ := hs5
  obtain ⟨step6,_join6,wide6,_word6,_ports6⟩ := hs6
  obtain ⟨step7,_join7,_wide7,_ports7,_choices7⟩ := hs7
  have ad7 := canonical_admissible _ _ _ e7Can
  have ad6 := canonical_admissible _ _ _ step6.1
  have ad5 := canonical_admissible _ _ _ step5.1
  have forward7 := (actual_forwardPrefix (columnSum e7 J7) J7 5 ad7 (by omega)).trans
    (image_five (columnSum e7 J7) J7 J6 e6 (by omega) step7.2.2.1)
  have forward6 := (actual_forwardPrefix (columnSum e6 J6) J6 5 ad6 (by omega)).trans
    (image_five (columnSum e6 J6) J6 J5 e5 (by omega) step6.2.2.1)
  have forward5 := (actual_forwardPrefix (columnSum e5 J5) J5 5 ad5 (by omega)).trans
    (image_five (columnSum e5 J5) J5 J4 e4 (by omega) step5.2.2.1)
  have bit7 : DecimalDigits.carry (columnSum e7 J7) (J7-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum e7 J7) J7 ad7.2.2.1
      (J7-5) (by omega)
    omega
  have bit6 : DecimalDigits.carry (columnSum e6 J6) (J6-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum e6 J6) J6 ad6.2.2.1
      (J6-5) (by omega)
    omega
  have bit5 : DecimalDigits.carry (columnSum e5 J5) (J5-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum e5 J5) J5 ad5.2.2.1
      (J5-5) (by omega)
    omega
  have forced := zero_fifth_three_images
    ⟨DecimalDigits.carry (columnSum e7 J7) (J7-5),bit7⟩
    ⟨DecimalDigits.carry (columnSum e6 J6) (J6-5),bit6⟩
    ⟨DecimalDigits.carry (columnSum e5 J5) (J5-5),bit5⟩
  dsimp only at forced
  rw [← full7,forward7,forward6,forward5] at forced
  change columnSum e4 J4 3=15 at forced
  have required := congrArg (fun s : List Nat => s.getD 3 0) word4
  change columnSum e4 J4 3=7+9*r at required
  omega

#print axioms fixed_source_ancestry_fifth_zero
#print axioms actual_twelve_eighteen_seven_plus_fifth_zero
#print axioms seven_step_one_zero_impossible
end P196.Actual196NongrowthAdjacency.OneZeroFifthExclusion
