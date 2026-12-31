import P196.Actual196TwoFourteenPZeroEndpointNext
import P196.Actual196FiveFamilyFinalFBalances
import P196.Agent104P620Witness.ActualPrefix

/-! SOURCE_ONLY_UNCOMPILED. Whole actual [12,7,4,13] exclusion.
The accepted e45/2be/e3a SAME ancestry is reused. Its three NG maps force
the earlier [1,10,17,10] fifth >=14. The accepted incoming NG/G pair
forces the same fifth <=12. No terminal11/14 guard is assumed. -/
namespace P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroThirteenExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FiveFamilyFinalF Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenPZeroPrehistory
open Actual196TwoFourteenPZeroAZero Actual196TwoFourteenPZeroAZeroGrowing
open Actual196TwoFourteenPZeroEndpointNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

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

private def IncomingTest (u W X a b : Nat) : Prop :=
  let g := forwardPrefix [5,9,4+4*u,W,X] a
  let d := forwardPrefix g b
  g.take 3=[10,18,8+9*u] ∧ d.take 4=[1,10,17,10]

private theorem incoming_fifth_upper :
    ∀ (u : Fin 2) (W X : Fin 19) (a b : Fin 2),
      IncomingTest u.val W.val X.val a.val b.val →
      (forwardPrefix
        (forwardPrefix [5,9,4+4*u.val,W.val,X.val] a.val) b.val).getD 4 0≤12 := by
  unfold IncomingTest
  decide

private def OutgoingTest (U X a b c : Nat) : Prop :=
  let f := forwardPrefix [1,10,17,U,X] a
  let e := forwardPrefix f b
  let d := forwardPrefix e c
  f.take 3=[3,1,16] ∧ e.take 4=[6,3,12,6] ∧ d.take 4=[12,7,4,13]

private theorem outgoing_fifth_lower :
    ∀ (U X : Fin 19) (a b c : Fin 2),
      OutgoingTest U.val X.val a.val b.val c.val →
      U.val=10 ∧ 14≤X.val := by
  unfold OutgoingTest
  decide

theorem actual_one_ten_seventeen_ten_fifth_upper
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[1,10,17,10]) :
    columnSum d L 4≤12 := by
  have wide : 6≤L := by
    by_cases enough : 6≤L
    · exact enough
    · have eq : L=5 := by omega
      have third := congrArg (fun s : List Nat => s.getD 2 0) word
      change columnSum d L 2=17 at third
      rw [eq] at third
      have center := odd_center_input d 2
      change columnSum d 5 2=2*d 2 at center
      omega
  obtain ⟨e,K,eCan,eJoin,_eWide,_eWidth,eMap,_eMode,u,x,uBit,_zeroLe,eWord,_tail⟩ :=
    actual_one_ten_high_growing_previous t L 0 10 d hL (by decide) can word
  have eWord' : wordPrefix (columnSum e K) 4=[10,18,8+9*u,x] := by
    simpa only [Nat.add_zero] using eWord
  obtain ⟨f,H,W,n,step,WBound,_nBit,_carry,_emission⟩ :=
    actual_ten_eighteen_azero_predecessor (t-1) K 0 u x e (by omega)
      (by decide) uBit (by omega) eCan eWord
  obtain ⟨fCan,fJoin,_fWidth,fMap,_fMode,_outWord,fWord,_fNo⟩ := step
  have fWord' : wordPrefix (columnSum f H) 4=[5,9,4+4*u,W] := by
    simpa only [Nat.add_zero] using fWord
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
  have test : IncomingTest u W (columnSum f H 4)
      (DecimalDigits.carry (columnSum f H) (H-5))
      (DecimalDigits.carry (columnSum e K) (K-5)) := by
    unfold IncomingTest
    dsimp only
    rw [← extend_four (columnSum f H) 5 9 (4+4*u) W fWord',fForward,eForward]
    have eThree := congrArg (List.take 3) eWord'
    change wordPrefix (columnSum e K) 3=[10,18,8+9*u] at eThree
    change wordPrefix (columnSum e K) 3=[10,18,8+9*u] ∧
      wordPrefix (columnSum d L) 4=[1,10,17,10]
    exact ⟨eThree,word⟩
  have upper := incoming_fifth_upper ⟨u,uBit⟩ ⟨W,WBound⟩
    ⟨columnSum f H 4,fifthBound⟩
    ⟨DecimalDigits.carry (columnSum f H) (H-5),fBit⟩
    ⟨DecimalDigits.carry (columnSum e K) (K-5),eBit⟩ test
  dsimp only at upper
  rw [← extend_four (columnSum f H) 5 9 (4+4*u) W fWord',fForward,eForward] at upper
  change columnSum d L 4≤12 at upper
  exact upper

theorem actual_twelve_seven_four_thirteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[12,7,4,13]) : False := by
  have wide : 5≤L := by
    by_cases enough : 5≤L
    · exact enough
    · have eq : L=4 := by omega
      have first := congrArg (fun s : List Nat => s.getD 0 0) word
      have fourth := congrArg (fun s : List Nat => s.getD 3 0) word
      change columnSum d L 0=12 at first
      change columnSum d L 3=13 at fourth
      have reflection := columnSum_symmetric d L 0 (by omega)
      rw [eq] at first fourth reflection
      change columnSum d 4 0=columnSum d 4 3 at reflection
      omega
  obtain ⟨e,K,eCan,eJoin,_eWidth,eMap,_eMode,_eNo,eWord⟩ :=
    actual_pzero_nongrowing_predecessor t L 0 1 0 0 1 d wide
      (by decide) (by decide) (by decide) (by decide) (by decide) can word
  change wordPrefix (columnSum e K) 4=[6,3,12,6] at eWord
  obtain ⟨f,H,w,g,N,v,second,third⟩ :=
    actual_six_three_high_two_predecessors (t-1) K 0 0 6 e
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
  have test : OutgoingTest v (columnSum g N 4)
      (DecimalDigits.carry (columnSum g N) (N-5))
      (DecimalDigits.carry (columnSum f H) (H-5))
      (DecimalDigits.carry (columnSum e K) (K-5)) := by
    unfold OutgoingTest
    dsimp only
    rw [← extend_four (columnSum g N) 1 10 17 v gWord,gForward,fForward,eForward]
    have fThree := congrArg (List.take 3) fWord
    change wordPrefix (columnSum f H) 3=[3,1,16] at fThree
    change wordPrefix (columnSum f H) 3=[3,1,16] ∧
      wordPrefix (columnSum e K) 4=[6,3,12,6] ∧
      wordPrefix (columnSum d L) 4=[12,7,4,13]
    exact ⟨fThree,eWord,word⟩
  have lower := outgoing_fifth_lower ⟨v,vBound⟩
    ⟨columnSum g N 4,fifthBound⟩
    ⟨DecimalDigits.carry (columnSum g N) (N-5),gBit⟩
    ⟨DecimalDigits.carry (columnSum f H) (H-5),fBit⟩
    ⟨DecimalDigits.carry (columnSum e K) (K-5),eBit⟩ test
  dsimp only at lower
  have gWordTen : wordPrefix (columnSum g N) 4=[1,10,17,10] := by
    simpa only [lower.1] using gWord
  have upper := actual_one_ten_seventeen_ten_fifth_upper (((t-1)-1)-1)
    N g (by omega) gCan gWordTen
  omega

theorem pzero_azero_bzero_z0_r1_c1_impossible
    (t L J7 n7 : Nat) (e7 : Nat → Nat)
    (source : PZeroActualSource t L J7 0 1 0 0 1 n7 e7) : False := by
  obtain ⟨can,_join,wide,_zBit,_rBit,_ports,_cut,word⟩ := source
  exact actual_twelve_seven_four_thirteen_impossible (t-7) J7 e7
    (by omega) can word

#print axioms actual_one_ten_seventeen_ten_fifth_upper
#print axioms actual_twelve_seven_four_thirteen_impossible
#print axioms pzero_azero_bzero_z0_r1_c1_impossible
end P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroThirteenExclusion
