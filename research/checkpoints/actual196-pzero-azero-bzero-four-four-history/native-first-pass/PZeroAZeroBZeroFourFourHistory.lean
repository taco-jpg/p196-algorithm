import P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroIncomingBounds

/-! SOURCE_ONLY_UNCOMPILED. Exact remaining [12,7,4,4] ancestry.
The source is a refinement, not an exclusion of this residual. -/
namespace P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourHistory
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

private def OutgoingFourFourTest (U X a b e : Nat) : Prop :=
  let f := forwardPrefix [1,10,17,U,X] a
  let g := forwardPrefix f b
  let d := forwardPrefix g e
  f.take 3=[3,1,16] ∧ g.take 4=[6,3,12,1] ∧ d.take 4=[12,7,4,4]

private theorem outgoing_four_four_fifth :
    ∀ (U X : Fin 19) (a b e : Fin 2),
      OutgoingFourFourTest U.val X.val a.val b.val e.val →
      U.val=9 ∧ 11≤X.val ∧
      (X.val=11 →
        (forwardPrefix (forwardPrefix
          (forwardPrefix [1,10,17,U.val,X.val] a.val) b.val) e.val).getD 4 0=9) := by
  unfold OutgoingFourFourTest
  decide

def FourFourAncestry (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K f H w g N,
    SameNongrowingFourStep t L d e K [12,7,4,4] [6,3,12,1] ∧
    SameNongrowingFourStep (t-1) K e f H [6,3,12,1] [3,1,16,w] ∧
    SameNongrowingFourStep ((t-1)-1) H f g N [3,1,16,w] [1,10,17,9] ∧
    wordPrefix (columnSum g N) 5=[1,10,17,9,11]

theorem actual_twelve_seven_four_four_history
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[12,7,4,4]) :
    columnSum d L 4=9 ∧ FourFourAncestry t L d := by
  have wide : 5≤L := by
    by_cases enough : 5≤L
    · exact enough
    · have eq : L=4 := by omega
      have first := congrArg (fun s : List Nat => s.getD 0 0) word
      have fourth := congrArg (fun s : List Nat => s.getD 3 0) word
      change columnSum d L 0=12 at first
      change columnSum d L 3=4 at fourth
      have reflection := columnSum_symmetric d L 0 (by omega)
      rw [eq] at first fourth reflection
      change columnSum d 4 0=columnSum d 4 3 at reflection
      omega
  obtain ⟨e,K,eCan,eJoin,_eWidth,eMap,_eMode,_eNo,eWord⟩ :=
    actual_pzero_nongrowing_predecessor t L 0 1 0 0 0 d wide
      (by decide) (by decide) (by decide) (by decide) (by decide) can word
  change wordPrefix (columnSum e K) 4=[6,3,12,1] at eWord
  obtain ⟨f,H,w,g,N,v,second,third⟩ :=
    actual_six_three_high_two_predecessors (t-1) K 0 0 1 e
      (by omega) (by decide) (by decide) eCan eWord
  have secondKeep := second
  have thirdKeep := third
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
  have test : OutgoingFourFourTest v (columnSum g N 4)
      (DecimalDigits.carry (columnSum g N) (N-5))
      (DecimalDigits.carry (columnSum f H) (H-5))
      (DecimalDigits.carry (columnSum e K) (K-5)) := by
    unfold OutgoingFourFourTest
    dsimp only
    rw [← extend_four (columnSum g N) 1 10 17 v gWord,gForward,fForward,eForward]
    have fThree := congrArg (List.take 3) fWord
    change wordPrefix (columnSum f H) 3=[3,1,16] at fThree
    change wordPrefix (columnSum f H) 3=[3,1,16] ∧
      wordPrefix (columnSum e K) 4=[6,3,12,1] ∧
      wordPrefix (columnSum d L) 4=[12,7,4,4]
    exact ⟨fThree,eWord,word⟩
  have selected := outgoing_four_four_fifth ⟨v,vBound⟩
    ⟨columnSum g N 4,fifthBound⟩
    ⟨DecimalDigits.carry (columnSum g N) (N-5),gBit⟩
    ⟨DecimalDigits.carry (columnSum f H) (H-5),fBit⟩
    ⟨DecimalDigits.carry (columnSum e K) (K-5),eBit⟩ test
  dsimp only at selected
  have vForm := selected.1
  have incoming := actual_one_ten_seventeen_fifth_bounds (((t-1)-1)-1)
    N v g (by omega) (by omega) (by omega) gCan gWord
  have incomingUpper := incoming.2
  have eleven : columnSum g N 4=11 := by
    have lower := selected.2.1
    omega
  have fifth := selected.2.2 eleven
  rw [← extend_four (columnSum g N) 1 10 17 v gWord,gForward,fForward,eForward] at fifth
  change columnSum d L 4=9 at fifth
  have first : SameNongrowingFourStep t L d e K [12,7,4,4] [6,3,12,1] :=
    ⟨eCan,eJoin,_eWidth,eMap,_eMode,word,eWord,_eNo⟩
  have thirdFixed : SameNongrowingFourStep ((t-1)-1) H f g N
      [3,1,16,w] [1,10,17,9] := by
    simpa only [vForm] using thirdKeep
  have terminal : wordPrefix (columnSum g N) 5=[1,10,17,9,11] := by
    simpa only [vForm,eleven] using extend_four (columnSum g N) 1 10 17 v gWord
  exact ⟨fifth,e,K,f,H,w,g,N,first,secondKeep,thirdFixed,terminal⟩

theorem actual_twelve_seven_four_four_width_ten
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[12,7,4,4]) : 10≤L := by
  have fifth := (actual_twelve_seven_four_four_history t L d hL can word).1
  have first := congrArg (fun s : List Nat => s.getD 0 0) word
  have second := congrArg (fun s : List Nat => s.getD 1 0) word
  have third := congrArg (fun s : List Nat => s.getD 2 0) word
  have fourth := congrArg (fun s : List Nat => s.getD 3 0) word
  change columnSum d L 0=12 at first
  change columnSum d L 1=7 at second
  change columnSum d L 2=4 at third
  change columnSum d L 3=4 at fourth
  by_cases enough : 10≤L
  · exact enough
  · have small : L=4 ∨ L=5 ∨ L=6 ∨ L=7 ∨ L=8 ∨ L=9 := by omega
    rcases small with rfl | rfl | rfl | rfl | rfl | rfl
    · have mirror := columnSum_symmetric d 4 0 (by decide)
      change columnSum d 4 0=columnSum d 4 3 at mirror
      omega
    · have mirror := columnSum_symmetric d 5 0 (by decide)
      change columnSum d 5 0=columnSum d 5 4 at mirror
      omega
    · have mirror := columnSum_symmetric d 6 1 (by decide)
      change columnSum d 6 1=columnSum d 6 4 at mirror
      omega
    · have mirror := columnSum_symmetric d 7 2 (by decide)
      change columnSum d 7 2=columnSum d 7 4 at mirror
      omega
    · have mirror := columnSum_symmetric d 8 3 (by decide)
      change columnSum d 8 3=columnSum d 8 4 at mirror
      omega
    · have center := odd_center_input d 4
      change columnSum d 9 4=2*d 4 at center
      omega

#print axioms actual_twelve_seven_four_four_history
#print axioms actual_twelve_seven_four_four_width_ten
end P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroFourFourHistory
