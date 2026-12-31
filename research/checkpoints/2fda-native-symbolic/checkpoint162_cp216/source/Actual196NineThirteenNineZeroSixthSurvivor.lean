import P196.Actual196ElevenSixOneThreeObstruction
import P196.Actual196NineThirteenNineZeroSixthEarlier

/-!
The second C prefix is excluded on its SAME actual growing predecessor.
The old complete zero-sixth history is retained literally, with only the
surviving first B/C pair appended to the same witnesses.
The outer growing incoming mode and original FirstHit alternatives are
not altered by this conditional history refinement.
-/
namespace Actual196NineThirteenNineZeroSixthSurvivor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196NineThirteenNineZeroSixthEarlier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem two_eight_seven_four_thirteen_source
    (s : List Nat) (h : OverflowTail [8,7,4,13] s 11 1 1) :
    ∃ a b, a<2 ∧ b<2 ∧ s.take 3=[6+9*a,1+9*b,3] := by
  obtain ⟨a,p,s1,hs0,ha,hp,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨b,q,s2,hs1,hb,hq,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨c,r,s3,hs2,hc,hr,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨d,z,_s4,_hs3,_hd,hz,hy3,hv3,_tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  obtain ⟨haa,hca⟩ := growing_source_balance
    2 6 1 a p q (by decide) (by decide) (by decide)
    ha hp hq hy0 hv0 hy1
  rw [hca,haa] at hv1
  rw [haa] at hy1
  obtain ⟨hbb,hcb⟩ := growing_source_balance
    6 1 p b q r (by decide) (by decide) hp
    hb hq hr hy1 hv1 hy2
  rw [hca,hcb,hbb] at hv2
  rw [hbb] at hy2
  obtain ⟨hcc,hccarry⟩ := growing_source_balance
    1 3 q c r z (by decide) (by decide) hq
    hc hr hz hy2 hv2 hy3
  rw [hca,hcb,hccarry,hcc] at hv3
  have hr0 : r=0 := by
    by_cases hzro : r=0
    · exact hzro
    · have hr1 : r=1 := by omega
      rw [hr1] at hv3
      simp only [SevenColumn.lowDigit,Nat.reduceMul,Nat.reduceAdd] at hv3
      have hm : (12+z)%10=2+z := by omega
      rw [hm] at hv3
      have hbound : (d+1)%10<10 := Nat.mod_lt _ (by decide)
      omega
  refine ⟨p,q,hp,hq,?_⟩
  rw [hs0,hs1,hs2,haa,hbb,hcc,hr0]
  rfl

theorem actual_two_eight_seven_four_thirteen_six_impossible
    (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[2,8,7,4,13,6]) : False := by
  have hdadm := canonical_admissible _ _ _ hd
  have h0 : columnSum d L 0=2 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : columnSum d L 1=8 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h5 : columnSum d L 5=6 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hL8 : 8≤L := by
    by_cases hlarge : 8≤L
    · exact hlarge
    · have hcases : L=6 ∨ L=7 := by omega
      rcases hcases with h6 | h7
      · subst L
        have href := hdadm.2.2.2.1 0 (by decide)
        change columnSum d 6 0=columnSum d 6 5 at href
        omega
      · subst L
        have href := hdadm.2.2.2.1 1 (by decide)
        change columnSum d 7 1=columnSum d 7 5 at href
        omega
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum d L) 4=[2,8,7,2+2*1] at hp4
  obtain ⟨e,K,he,_hK,_ht,hKL,_hwidth,hcols,hg⟩ :=
    Actual196NineThirteenNineZeroSixthEarlier.actual_two_eight_seven_small_fourth_growing_predecessor
      t L 1 d hL (by decide) hd hp4
  have hp5 := congrArg (fun xs : List Nat => xs.take 5) hp
  change wordPrefix (columnSum d L) 5=[2,8,7,4,13] at hp5
  have hip : wordPrefix (nextColumns (columnSum e K) K) 5=[2,8,7,4,13] := by
    calc
      wordPrefix (nextColumns (columnSum e K) K) 5=wordPrefix (columnSum d L) 5 := by
        change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
          nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
          nextColumns (columnSum e K) K 4]=
          [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega)]
      _ = [2,8,7,4,13] := hp5
  have frame := growing_prefix_frame 2 [8,7,4,13] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 5≤K; omega) hg hip
  obtain ⟨a,b,ha,hb,hpre⟩ := two_eight_seven_four_thirteen_source _ frame.2
  change [columnSum e K 1,columnSum e K 2,columnSum e K 3]=[6+9*a,1+9*b,3] at hpre
  have hzero : columnSum e K 0=11 := frame.1
  have hpre4 : wordPrefix (columnSum e K) 4=[11,6+9*a,1+9*b,3] := by
    change columnSum e K 0::[columnSum e K 1,columnSum e K 2,columnSum e K 3]=_
    rw [hzero]
    exact congrArg (List.cons 11) hpre
  exact Actual196ElevenSixOneThreeObstruction.actual_eleven_six_one_three_impossible
    (t-1) K a b e (by omega) ha hb he hpre4

def FourSixteenFourteenZeroSixthSurvivorHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ c K e H,
    Canonical (orbit 196 (t-1)) c K ∧ K=L ∧ 6≤K ∧ t-1<t ∧
    nextWidth (columnSum c K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum c K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum c K) K=0 ∧
    ((wordPrefix (columnSum d L) 6=[4,16,14,4,7,3] ∧
      wordPrefix (columnSum c K) 6=[2,8,7,2,3,11]) ∨
     (wordPrefix (columnSum d L) 6=[4,16,14,9,6,13] ∧
      wordPrefix (columnSum c K) 6=[2,8,7,4,13,6])) ∧
    Canonical (orbit 196 (t-2)) e H ∧ 5≤H ∧ t-2<t-1 ∧
    H+1=K ∧ nextWidth (columnSum e H) H=K ∧
    (∀ i, i<K → nextColumns (columnSum e H) H i=columnSum c K i) ∧
    DecimalDigits.carry (columnSum e H) H=1 ∧
    wordPrefix (columnSum d L) 6=[4,16,14,4,7,3] ∧
    wordPrefix (columnSum c K) 6=[2,8,7,2,3,11]

theorem refine_four_sixteen_fourteen_zero_sixth_survivor
    (t L : Nat) (d : Nat → Nat)
    (old : FourSixteenFourteenZeroSixthEarlierHistory t L d) :
    FourSixteenFourteenZeroSixthSurvivorHistory t L d := by
  obtain ⟨c,K,e,H,hc,hKL,hK,ht,hwidth,hcols,hmode,hcases,
    he,hH,htE,hHK,hewidth,hecols,hemode⟩ := old
  have hfirst : wordPrefix (columnSum d L) 6=[4,16,14,4,7,3] ∧
      wordPrefix (columnSum c K) 6=[2,8,7,2,3,11] := by
    rcases hcases with hfour | hnine
    · exact hfour
    · exact False.elim (actual_two_eight_seven_four_thirteen_six_impossible
        (t-1) K c hK hc hnine.2)
  exact ⟨c,K,e,H,hc,hKL,hK,ht,hwidth,hcols,hmode,hcases,
    he,hH,htE,hHK,hewidth,hecols,hemode,hfirst.1,hfirst.2⟩

theorem four_sixteen_fourteen_zero_sixth_survivor_preserves
    (t L : Nat) (d : Nat → Nat)
    (old : FourSixteenFourteenZeroSixthSurvivorHistory t L d) :
    FourSixteenFourteenZeroSixthEarlierHistory t L d := by
  obtain ⟨c,K,e,H,hc,hKL,hK,ht,hwidth,hcols,hmode,hcases,
    he,hH,htE,hHK,hewidth,hecols,hemode,_hfirst,_hcfirst⟩ := old
  exact ⟨c,K,e,H,hc,hKL,hK,ht,hwidth,hcols,hmode,hcases,
    he,hH,htE,hHK,hewidth,hecols,hemode⟩

theorem actual_four_sixteen_fourteen_zero_sixth_survivor
    (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[4,16,14,4,7,3] ∨
      wordPrefix (columnSum d L) 6=[4,16,14,9,6,13]) :
    FourSixteenFourteenZeroSixthSurvivorHistory t L d :=
  refine_four_sixteen_fourteen_zero_sixth_survivor t L d
    (actual_four_sixteen_fourteen_zero_sixth_earlier t L d hL hd hp)

#print axioms actual_two_eight_seven_four_thirteen_six_impossible
#print axioms refine_four_sixteen_fourteen_zero_sixth_survivor
#print axioms four_sixteen_fourteen_zero_sixth_survivor_preserves
#print axioms actual_four_sixteen_fourteen_zero_sixth_survivor

end Actual196NineThirteenNineZeroSixthSurvivor
