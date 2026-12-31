import P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroIncomingBounds

/-! SOURCE_ONLY_UNCOMPILED. Remove both b=0,z=r=1 residuals in the
original supplied SevenStepFrame. No terminal-fifth guard is assumed. -/
namespace P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroZRoneExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FiveFamilyFinalF Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenPZeroPrehistory
open Actual196TwoFourteenPZeroAZero
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroIncomingBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 32000000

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

private def OutgoingZRoneTest (c U X a b e : Nat) : Prop :=
  let f := forwardPrefix [1,10,17,U,X] a
  let g := forwardPrefix f b
  let d := forwardPrefix g e
  f.take 3=[3,1,16] ∧ g.take 4=[6,3,13,(6+9*c)/2] ∧
    d.take 4=[12,7,6,7+9*c]

private theorem outgoing_zrone_fifth :
    ∀ (c : Fin 2) (U X : Fin 19) (a b e : Fin 2),
      OutgoingZRoneTest c.val U.val X.val a.val b.val e.val →
      U.val=15+c.val ∧ (X.val≤4 ∨ X.val=9) ∧
      (X.val=9 →
        (forwardPrefix (forwardPrefix
          (forwardPrefix [1,10,17,U.val,X.val] a.val) b.val) e.val).getD 4 0
          =18-9*c.val) := by
  unfold OutgoingZRoneTest
  decide

private theorem czero_three_step_fourth :
    ∀ (a b c : Fin 2),
      (forwardPrefix (forwardPrefix
        (forwardPrefix [12,7,6,7,18] a.val) b.val) c.val).getD 3 0=17 := by
  decide

private theorem cone_first_fifth_small :
    ∀ (a : Fin 2),
      (forwardPrefix [12,7,6,16,9] a.val).getD 4 0≤7 := by
  decide

theorem actual_twelve_seven_six_seven_plus_fifth
    (t L c : Nat) (d : Nat → Nat) (hL : 4≤L) (hC : c<2)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[12,7,6,7+9*c]) :
    columnSum d L 4=18-9*c := by
  have wide : 5≤L := by
    by_cases enough : 5≤L
    · exact enough
    · have eq : L=4 := by omega
      have first := congrArg (fun s : List Nat => s.getD 0 0) word
      have fourth := congrArg (fun s : List Nat => s.getD 3 0) word
      change columnSum d L 0=12 at first
      change columnSum d L 3=7+9*c at fourth
      have reflection := columnSum_symmetric d L 0 (by omega)
      rw [eq] at first fourth reflection
      change columnSum d 4 0=columnSum d 4 3 at reflection
      omega
  obtain ⟨e,K,eCan,eJoin,_eWidth,eMap,_eMode,_eNo,eWord⟩ :=
    actual_pzero_nongrowing_predecessor t L 1 1 0 0 c d wide
      (by decide) (by decide) (by decide) (by decide) hC can word
  simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add] at eWord
  change wordPrefix (columnSum e K) 4=[6,3,13,(6+9*c)/2] at eWord
  obtain ⟨f,H,w,g,N,v,second,third⟩ :=
    actual_six_three_high_two_predecessors (t-1) K 1 0 ((6+9*c)/2) e
      (by omega) (by decide) (by decide) eCan eWord
  obtain ⟨fCan,fJoin,_fWidth,fMap,_fMode,_fOut,fWord,_fNo⟩ := second
  obtain ⟨gCan,gJoin,_gWidth,gMap,_gMode,_gOut,gWord,_gNo⟩ := third
  change wordPrefix (columnSum f H) 4=[3,1,16,w] at fWord
  change wordPrefix (columnSum g N) 4=[1,10,17,v] at gWord
  have eAd := canonical_admissible _ _ _ eCan
  have fAd := canonical_admissible _ _ _ fCan
  have gAd := canonical_admissible _ _ _ gCan
  have eForward := (actual_forwardPrefix (columnSum e K) K 5 eAd (by omega)).trans
    (image_five (columnSum e K) K L d (by omega) eMap)
  have fForward := (actual_forwardPrefix (columnSum f H) H 5 fAd (by omega)).trans
    (image_five (columnSum f H) H K e (by omega) fMap)
  have gForward := (actual_forwardPrefix (columnSum g N) N 5 gAd (by omega)).trans
    (image_five (columnSum g N) N H f (by omega) gMap)
  have eBit : DecimalDigits.carry (columnSum e K) (K-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum e K) K eAd.2.2.1
      (K-5) (by omega)
    omega
  have fBit : DecimalDigits.carry (columnSum f H) (H-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum f H) H fAd.2.2.1
      (H-5) (by omega)
    omega
  have gBit : DecimalDigits.carry (columnSum g N) (N-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum g N) N gAd.2.2.1
      (N-5) (by omega)
    omega
  have vBound : v<19 := by
    have value := congrArg (fun s : List Nat => s.getD 3 0) gWord
    change columnSum g N 3=v at value
    have bound := gAd.2.2.1 3 (by omega)
    omega
  have fifthBound : columnSum g N 4<19 := by
    have bound := gAd.2.2.1 4 (by omega)
    omega
  have test : OutgoingZRoneTest c v (columnSum g N 4)
      (DecimalDigits.carry (columnSum g N) (N-5))
      (DecimalDigits.carry (columnSum f H) (H-5))
      (DecimalDigits.carry (columnSum e K) (K-5)) := by
    unfold OutgoingZRoneTest
    dsimp only
    rw [← extend_four (columnSum g N) 1 10 17 v gWord,gForward,fForward,eForward]
    have fThree := congrArg (List.take 3) fWord
    change wordPrefix (columnSum f H) 3=[3,1,16] at fThree
    change wordPrefix (columnSum f H) 3=[3,1,16] ∧
      wordPrefix (columnSum e K) 4=[6,3,13,(6+9*c)/2] ∧
      wordPrefix (columnSum d L) 4=[12,7,6,7+9*c]
    exact ⟨fThree,eWord,word⟩
  have selected := outgoing_zrone_fifth ⟨c,hC⟩ ⟨v,vBound⟩
    ⟨columnSum g N 4,fifthBound⟩
    ⟨DecimalDigits.carry (columnSum g N) (N-5),gBit⟩
    ⟨DecimalDigits.carry (columnSum f H) (H-5),fBit⟩
    ⟨DecimalDigits.carry (columnSum e K) (K-5),eBit⟩ test
  dsimp only at selected
  have vForm := selected.1
  have incoming := actual_one_ten_seventeen_fifth_bounds (((t-1)-1)-1)
    N v g (by omega) (by omega) (by omega) gCan gWord
  have incomingLow := incoming.1
  have ninth : columnSum g N 4=9 := by
    rcases selected.2.1 with small | nine
    · omega
    · exact nine
  have fifth := selected.2.2 ninth
  rw [← extend_four (columnSum g N) 1 10 17 v gWord,gForward,fForward,eForward] at fifth
  change columnSum d L 4=18-9*c at fifth
  exact fifth

theorem seven_step_pzero_azero_bzero_zrone_impossible
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 n0 n4 c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 0 1 1 n0 n4 0 0 c n7) : False := by
  have source := seven_step_pzero_actual_source t L d e1 e2 e3 e4 e5 e6 e7
    J1 J2 J3 J4 J5 J6 J7 0 1 1 n0 n4 0 0 c n7 history rfl
  obtain ⟨can7,_totalJoin,wide7,_zBit,_rBit,ports7,_low7,word7⟩ := source
  have cBit : c<2 := ports7.2.2.1
  have fifth7 := actual_twelve_seven_six_seven_plus_fifth (t-7) J7 c e7
    (by omega) cBit can7 word7
  have word7Five : wordPrefix (columnSum e7 J7) 5=[12,7,6,7+9*c,18-9*c] := by
    simpa only [fifth7] using
      extend_four (columnSum e7 J7) 12 7 6 (7+9*c) word7
  obtain ⟨_word0,_room0,_s1,_s2,_s3,s4,s5,s6,s7⟩ := history
  obtain ⟨_step4,_join4,wide4,_ports4,_carry4,word4,_small46,_small47,_small4⟩ := s4
  obtain ⟨step5,_join5,wide5,_word5,_ports5⟩ := s5
  obtain ⟨step6,_join6,wide6,_word6,ports6⟩ := s6
  obtain ⟨step7,_join7,_wide7,_ports7,_cases7⟩ := s7
  have ad7 := canonical_admissible _ _ _ can7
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
  have cCases : c=0 ∨ c=1 := by omega
  rcases cCases with rfl | rfl
  · have conflict := czero_three_step_fourth
      ⟨DecimalDigits.carry (columnSum e7 J7) (J7-5),bit7⟩
      ⟨DecimalDigits.carry (columnSum e6 J6) (J6-5),bit6⟩
      ⟨DecimalDigits.carry (columnSum e5 J5) (J5-5),bit5⟩
    dsimp only at conflict
    rw [← word7Five,forward7,forward6,forward5] at conflict
    change columnSum e4 J4 3=17 at conflict
    have required := congrArg (fun s : List Nat => s.getD 3 0) word4
    change columnSum e4 J4 3=16 at required
    omega
  · have small := cone_first_fifth_small
      ⟨DecimalDigits.carry (columnSum e7 J7) (J7-5),bit7⟩
    dsimp only at small
    rw [← word7Five,forward7] at small
    change columnSum e6 J6 4≤7 at small
    have high6 : DecimalDigits.carry (columnSum e6 J6) (J6-4)=1 := by
      obtain ⟨_,_,_,high,_,_,_,_,_⟩ := ports6
      simpa using high
    have reverse := (folded_carry_transition (columnSum e6 J6) J6 4
      (by omega) ad6.2.2.2.1).2
    rw [show J6-1-4=J6-5 by omega,high6] at reverse
    omega

#print axioms actual_twelve_seven_six_seven_plus_fifth
#print axioms seven_step_pzero_azero_bzero_zrone_impossible
end P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroZRoneExclusion
