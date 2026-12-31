import P196.Actual196FourteenSourceEighteenOneGrowingContinuation
import P196.Actual196TwoFourteenOuterBoundaryDescent
import P196.Actual196FiveFamilyFinalFBalances
import P196.Agent104P620Witness.ActualPrefix

/-! SOURCE_ONLY_UNCOMPILED. The SAME two predecessors of actual [15,3,6,0]
force its fifth column <=4. Its retained Eighteen growing image has the same
fifth, contradicting the reverse carry=1. No terminal11/14 premise is used. -/
namespace P196.Actual196NongrowthAdjacency.EighteenGrowingFifthExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FiveFamilyFinalF
open Actual196FourteenSourceEighteenBranch Actual196FourteenSourceEighteenModes
open Actual196FourteenSourceEighteenOneGrowing
open Actual196FourteenSourceEighteenOneGrowingContinuation
open Actual196FourteenSourceEighteenOneNongrowing
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceEighteenNongrowingReturn
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenEighteenDescent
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

private def TwoStepTest (b z X a c : Nat) : Prop :=
  let g := forwardPrefix [16,13,8+9*b,1+9*z,X] a
  let f := forwardPrefix g c
  g.take 4=[7,11,12,9] ∧ f.take 4=[15,3,6,0]

private theorem two_step_fifth_bound :
    ∀ (b z : Fin 2) (X : Fin 19) (a c : Fin 2),
      TwoStepTest b.val z.val X.val a.val c.val →
      (forwardPrefix
        (forwardPrefix [16,13,8+9*b.val,1+9*z.val,X.val] a.val) c.val).getD 4 0≤4 := by
  unfold TwoStepTest
  decide

private theorem small_fifteen_image :
    ∀ (F : Fin 5) (b : Fin 2),
      forwardPrefix [15,3,6,0,F.val] b.val=[6,9,9,6,F.val] := by decide

theorem actual_fifteen_three_six_zero_fifth_upper
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[15,3,6,0]) :
    columnSum d L 4≤4 := by
  obtain ⟨_word,wide,e,K,eCan,eJoin,_eWidth,eMap,_eMode,_eNo,eWord,
    f,H,fCan,fJoin,_fWidth,fMap,a,b,z,n,ports⟩ :=
    actual_fifteen_three_six_zero_ancestry t L d hL can word
  obtain ⟨aBit,bBit,zBit,_nBit,_fMode,_lo1,_lo2,_lo3,_lo4,
    _hi1,_hi2,_hi3,_hi4,fWord⟩ := ports
  have aOne := actual_sixteen_first_bit_one
    ((t-1)-1) H a b z f (by omega) aBit bBit zBit fCan fWord
  have fWord' : wordPrefix (columnSum f H) 4=[16,13,8+9*b,1+9*z] := by
    simpa only [aOne,Nat.mul_one] using fWord
  have eAd := canonical_admissible _ _ _ eCan
  have fAd := canonical_admissible _ _ _ fCan
  have eForward := (actual_forwardPrefix (columnSum e K) K 5 eAd (by omega)).trans
    (image_five (columnSum e K) K L d (by omega) eMap)
  have fForward := (actual_forwardPrefix (columnSum f H) H 5 fAd (by omega)).trans
    (image_five (columnSum f H) H K e (by omega) fMap)
  have eBit : DecimalDigits.carry (columnSum e K) (K-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum e K) K eAd.2.2.1
      (K-5) (by omega)
    omega
  have fBit : DecimalDigits.carry (columnSum f H) (H-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum f H) H fAd.2.2.1
      (H-5) (by omega)
    omega
  have fifthBound : columnSum f H 4<19 := by
    have bound := fAd.2.2.1 4 (by omega)
    omega
  have test : TwoStepTest b z (columnSum f H 4)
      (DecimalDigits.carry (columnSum f H) (H-5))
      (DecimalDigits.carry (columnSum e K) (K-5)) := by
    unfold TwoStepTest
    dsimp only
    rw [← extend_four (columnSum f H) 16 13 (8+9*b) (1+9*z) fWord',
      fForward,eForward]
    change wordPrefix (columnSum e K) 4=[7,11,12,9] ∧
      wordPrefix (columnSum d L) 4=[15,3,6,0]
    exact ⟨eWord,word⟩
  have bound := two_step_fifth_bound ⟨b,bBit⟩ ⟨z,zBit⟩
    ⟨columnSum f H 4,fifthBound⟩
    ⟨DecimalDigits.carry (columnSum f H) (H-5),fBit⟩
    ⟨DecimalDigits.carry (columnSum e K) (K-5),eBit⟩ test
  dsimp only at bound
  rw [← extend_four (columnSum f H) 16 13 (8+9*b) (1+9*z) fWord',
    fForward,eForward] at bound
  change columnSum d L 4≤4 at bound
  exact bound

theorem supplied_six_nine_nine_growing_impossible
    (t K H r : Nat) (e f : Nat → Nat) (hK : 5≤K)
    (eCan : Canonical (orbit 196 t) e K)
    (fCan : Canonical (orbit 196 (t-1)) f H)
    (join : H+1=K)
    (ports : EighteenBranchNongrowingPorts (columnSum e K) K r 1)
    (map : ∀ i, i<K → nextColumns (columnSum f H) H i=columnSum e K i)
    (alternatives : SixNineNineGrowingCases (columnSum f H) H r 1) : False := by
  have refined := actual_six_nine_nine_growing_refined_history
    (t-1) H r 1 f (by omega) fCan alternatives
  obtain ⟨_old,_rOne,_cOne,_n,_fPorts,ancestry⟩ := refined
  have fWord := ancestry.1
  have fWide := ancestry.2.1
  have fSmall := actual_fifteen_three_six_zero_fifth_upper
    (t-1) H f (by omega) fCan fWord
  have fAd := canonical_admissible _ _ _ fCan
  have eAd := canonical_admissible _ _ _ eCan
  have fForward := (actual_forwardPrefix (columnSum f H) H 5 fAd (by omega)).trans
    (image_five (columnSum f H) H K e hK map)
  have fBit : DecimalDigits.carry (columnSum f H) (H-5)<2 := by
    have bound := DecimalDigits.carry_bounded (columnSum f H) H fAd.2.2.1
      (H-5) (by omega)
    omega
  have image := small_fifteen_image ⟨columnSum f H 4,by omega⟩
    ⟨DecimalDigits.carry (columnSum f H) (H-5),fBit⟩
  dsimp only at image
  rw [← extend_four (columnSum f H) 15 3 6 0 fWord,fForward] at image
  have equalFifth := congrArg (fun xs : List Nat => xs.getD 4 0) image
  change columnSum e K 4=columnSum f H 4 at equalFifth
  have eSmall : columnSum e K 4≤4 := by omega
  obtain ⟨_rBit,_cBit,_mode,_lo1,_lo2,_lo3,_lo4,
    _hi1,_hi2,_hi3,highFour,_word⟩ := ports
  have reflected := columnSum_symmetric e K 4 (by omega)
  have index : K-1-4=K-5 := by omega
  rw [index] at reflected
  have bitBound := DecimalDigits.carry_bounded (columnSum e K) K eAd.2.2.1
    (K-5) (by omega)
  have boundary : K-4=(K-5)+1 := by omega
  have zero : DecimalDigits.carry (columnSum e K) (K-4)=0 := by
    rw [boundary]
    change (columnSum e K (K-5)+DecimalDigits.carry (columnSum e K) (K-5))/10=0
    rw [← reflected]
    apply Nat.div_eq_of_lt
    omega
  omega

theorem twelve_eighteen_one_prehistory_earlier
    (t L r : Nat) (d : Nat → Nat) (hL : 5≤L)
    (parent : TwelveEighteenOnePrehistory t L r d) :
    TwelveEighteenOnePrehistory t L r d ∧ EarlierFourteen t L := by
  have original := parent
  obtain ⟨e,K,eCan,eJoin,_eWidth,_eMap,ePorts,
    f,H,fCan,_fWidth,fMap,modes⟩ := parent
  rcases modes with nongrowing | growing
  · obtain ⟨fJoin,_fPorts,third⟩ := nongrowing
    obtain ⟨g,J,gCan,gJoin,gWide,gTime,_gLess,gWord⟩ :=
      three_four_nine_one_earlier_fourteen ((t-1)-1) H r f third
    have time : ((t-1)-1)-7=t-9 := by omega
    refine ⟨original,g,J,?_,by omega,gWide,by omega,by omega,gWord⟩
    simpa only [time] using gCan
  · exact False.elim (supplied_six_nine_nine_growing_impossible
      (t-1) K H r e f (by omega) eCan fCan growing.1 ePorts fMap growing.2)

theorem actual_twelve_eighteen_earlier_fourteen
    (t L r c : Nat) (d : Nat → Nat) (hL : 5≤L) (hr : r<2) (hc : c<2)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[12,18,18,2+2*r+9*c]) :
    EarlierFourteen t L := by
  have choices : c=0 ∨ c=1 := by omega
  rcases choices with rfl | rfl
  · have first : wordPrefix (columnSum d L) 4=[12,18,18,2+2*r] := by
      simpa only [Nat.mul_zero,Nat.add_zero] using word
    exact actual_twelve_eighteen_zero_earlier_fourteen t L r d hL hr can first
  · have first : wordPrefix (columnSum d L) 4=[12,18,18,11+2*r] := by
      have rearrange : 2+2*r+9*1=11+2*r := by omega
      simpa only [rearrange] using word
    have parent := actual_twelve_eighteen_one_prehistory t L r d hL hr can first
    exact (twelve_eighteen_one_prehistory_earlier t L r d hL parent).2

theorem seven_step_eighteen_strict_return
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (hpone : p = 1) (hzone : z = 1) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧ SixteenStepReturn t L := by
  have original := history
  obtain ⟨_hp,_hL,hs1,hs2,hs3,hs4,hs5,hs6,hs7⟩ := history
  obtain ⟨_step1,hJ1,_pref1,_ports1⟩ := hs1
  obtain ⟨_step2,hJ2,_bound2,_ports2,_pref2,_center2⟩ := hs2
  obtain ⟨_step3,hJ3,_bound3,_pref3,_ports3⟩ := hs3
  obtain ⟨_step4,hJ4,_bound4,ports4,_carry4,_pref4,_small46,_small47,_small4⟩ := hs4
  obtain ⟨_step5,hJ5,_bound5,_pref5,_ports5⟩ := hs5
  obtain ⟨_step6,hJ6,_bound6,_pref6,_ports6⟩ := hs6
  obtain ⟨step7,hJ7,bound7,ports7,cases7⟩ := hs7
  have hr : r < 2 := ports4.2.2.1
  have hc : c < 2 := ports7.2.2.1
  have he7 : Canonical (orbit 196 (t-7)) e7 J7 := by
    simpa only [Nat.sub_sub] using step7.1
  have hshape : wordPrefix (columnSum e7 J7) 4 = [12,18,18,2+2*r+9*c] := by
    rcases cases7 with h | h | h | h
    · have hpzero := h.1
      omega
    · have hzzero := h.2.1
      omega
    · have hzzero := h.2.1
      omega
    · exact h.2.2.2.2.1
  have earlier := actual_twelve_eighteen_earlier_fourteen
    (t-7) J7 r c e7 bound7 hr hc he7 hshape
  exact ⟨original,earlier_fourteen_after_seven t L J7 (by omega) earlier⟩

theorem seven_step_return_or_two_residuals
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7) :
    SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 ∧
      (SixteenStepReturn t L ∨ p=0 ∨ (p=1 ∧ z=0 ∧ r=1)) := by
  have ports4 := history.2.2.2.2.2.1.2.2.2.1
  have pBit : p<2 := ports4.1
  have zBit : z<2 := ports4.2.1
  refine ⟨history,?_⟩
  by_cases pZero : p=0
  · exact Or.inr (Or.inl pZero)
  · have pOne : p=1 := by omega
    by_cases zZero : z=0
    · have boundary := seven_step_boundary_condition t L d e1 e2 e3 e4 e5 e6 e7
        J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history pOne
      have rOne : r=1 := by rcases boundary with h | h <;> omega
      exact Or.inr (Or.inr ⟨pOne,zZero,rOne⟩)
    · have zOne : z=1 := by omega
      exact Or.inl (seven_step_eighteen_strict_return t L d e1 e2 e3 e4 e5 e6 e7
        J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history pOne zOne).2

#print axioms actual_fifteen_three_six_zero_fifth_upper
#print axioms supplied_six_nine_nine_growing_impossible
#print axioms twelve_eighteen_one_prehistory_earlier
#print axioms actual_twelve_eighteen_earlier_fourteen
#print axioms seven_step_eighteen_strict_return
#print axioms seven_step_return_or_two_residuals
end P196.Actual196NongrowthAdjacency.EighteenGrowingFifthExclusion
