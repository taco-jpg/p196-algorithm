import P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveFourNineFourteen
import P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineFirstExit
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineWidthThirtyOne

private theorem thirty_center_eleven_excluded
    (q : Nat → Nat) (hq : Admissible 30 q)
    (hcQ : carry q 30 = 1)
    (hcS : carry (nextColumns q 30) 31 = 0)
    (hcZ : carry (nextColumns (nextColumns q 30) 31) 31 = 0)
    (hQ14 : q 14 = 11) (hQL15 : carry q 15 = 1)
    (hSL15 : carry (nextColumns q 30) 15 = 0)
    (hZL15 : carry (nextColumns (nextColumns q 30) 31) 15 = 0)
    (hSmall : nextColumns (nextColumns (nextColumns q 30) 31) 31 15 ≤ 9) :
    False := by
  let S := nextColumns q 30
  let Z := nextColumns S 31
  let W := nextColumns Z 31
  change carry S 31 = 0 at hcS
  change carry Z 31 = 0 at hcZ
  change carry S 15 = 0 at hSL15
  change carry Z 15 = 0 at hZL15
  change W 15 ≤ 9 at hSmall
  have hReflect := hq.2.2.2.1 14 (by decide)
  change q 14 = q 15 at hReflect
  have hQ15 : q 15 = 11 := by omega
  have hS15 : S 15 = 4 := by
    have h := folded_emission_overflow q 30 15 (by decide) hcQ
    change S 15 = (q 15+carry q 15)%10+extended q 30 15 at h
    simpa [extended,output,hQ15,hQL15] using h
  have wQ : nextWidth q 30 = 31 := by simp [nextWidth,hcQ]
  have hSAdm : Admissible 31 S := by
    simpa only [wQ] using NormalizationBridge.admissible_next q 30 hq
  have wS : nextWidth S 31 = 31 := by simp [nextWidth,hcS]
  have hZAdm : Admissible 31 Z := by
    simpa only [wS] using NormalizationBridge.admissible_next S 31 hSAdm
  have hZ15 : Z 15 = 8 := by
    have h := folded_emission_no_overflow S 31 15 (by decide) hSAdm.2.2.2.1 hcS
    change Z 15 = (S 15+carry S 15)%10+(S 15+carry S 15)%10 at h
    simpa [hS15,hSL15] using h
  have hW15 : W 15 = 16 := by
    have h := folded_emission_no_overflow Z 31 15 (by decide) hZAdm.2.2.2.1 hcZ
    change W 15 = (Z 15+carry Z 15)%10+(Z 15+carry Z 15)%10 at h
    simpa [hZ15,hZL15] using h
  omega


private theorem width_thirty_center_eleven_excluded
    (q : Nat → Nat) (L : Nat) (hL : L=30) (hq : Admissible L q)
    (hcQ : carry q L=1)
    (hcS : carry (nextColumns q L) (L+1)=0)
    (hcZ : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hQ14 : q 14=11) (hQL15 : carry q 15=1)
    (hSL15 : carry (nextColumns q L) 15=0)
    (hZL15 : carry (nextColumns (nextColumns q L) (L+1)) 15=0)
    (hSmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) 15≤9) :
    False := by
  subst L
  exact thirty_center_eleven_excluded q hq hcQ hcS hcZ hQ14
    hQL15 hSL15 hZL15 hSmall


private theorem near_width_exit_index (L j : Nat)
    (hj : 14≤j) (hhalf : 2*j+1≤L) (hwidth : ¬31≤L) : j=14 := by
  omega

private theorem nine_not_exit (q : Nat)
    (hexit : q=10 ∨ q=11 ∨ q=14) (hnine : q=9) : False := by
  omega

private theorem near_width_is_thirty (L : Nat)
    (hlower : 29≤L) (hupper : ¬31≤L) (hne : L≠29) : L=30 := by
  omega

private theorem width_twenty_nine_back_index (L : Nat) (hL : L=29) :
    L-15=14 := by
  omega

private theorem width_thirty_back_index (L : Nat) (hL : L=30) :
    L-15=15 := by
  omega

private theorem zero_one_collision (n : Nat) (hzero : n=0) (hone : n=1) :
    False := by
  omega

private theorem width_thirty_positions (L : Nat) (hL : L=30) :
    14<L ∧ 14<L+1 ∧ 15<L+1 := by
  omega


theorem actual196_five_four_nine_width_thirty_one
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (hp : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = [1,7,15,11,6,14])
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (nextColumns (columnSum d L) L) L = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum d L) L) L) L = 0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L = 1)
    (hcS : carry (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L+1) = 0)
    (hcZ : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns (columnSum d L) L) L) L) L) (L+1)) (L+1) = 0)
    (hpal : Palindrome (orbit 196 (t+7))) :
    (
    (
    (
    (
(
    (
(
    (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let eta := carry u (L-11)
    let theta := carry T (L-11)
    let phi := carry R (L-11)
    (
    ((((10 ≤ L ∧ (Q 5 = 15 ∨ Q 5 = 16 ∨ Q 5 = 17) ∧
    (u 6 = 1 ∨ u 6 = 2 ∨ u 6 = 3 ∨ u 6 = 9) ∧
    (Q 5 = 16 →
      u 6 = 9 ∧ carry u (L-7) = 0 ∧ T 6 = 9 ∧
      carry T (L-7) = 1 ∧ R 6 = 9 ∧ carry R (L-7) = 0) ∧
    (Q 5 = 17 →
      u 6 = 9 ∧ carry u (L-7) = 0 ∧ T 6 = 9 ∧
      carry T (L-7) = 1 ∧ R 6 = 9 ∧ carry R (L-7) = 1)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      11 ≤ L ∧ u 7 = 9 ∧ T 7 = 9 ∧ R 7 = 9 ∧
      carry u (L-8) = 0 ∧ carry T (L-8) = 1 ∧
      carry R (L-8) = Q 5 - 16 ∧
      carry u 8 = 1 ∧ carry T 8 = 0)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      12 ≤ L ∧ u 8 = 9 ∧ T 8 = 9 ∧ R 8 = 9 ∧
      carry u (L-9) = 0 ∧ carry T (L-9) = 1 ∧
      carry R (L-9) = Q 5 - 16 ∧
      carry u 9 = 1 ∧ carry T 9 = 0)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      16 ≤ L ∧ u 9 = 9 ∧ T 9 = 9 ∧ R 9 = 9 ∧
      carry u (L-10) = 0 ∧ carry T (L-10) = 1 ∧
      carry R (L-10) = Q 5 - 16 ∧
      carry u 10 = 1 ∧ carry T 10 = 0)) ∧
    (Q 5 = 16 ∨ Q 5 = 17 →
      18 ≤ L ∧ (eta ≤ 1 ∧ theta ≤ 1 ∧ phi ≤ 1 ∧
    (u 10 = 4 ∨ u 10 = 5 ∨ u 10 = 9) ∧
    (u 10 = 9 →
      eta = 0 ∧ T 10 = 9 ∧ theta = 1 ∧ R 10 = 9 ∧
      carry R (L-10) = phi ∧ carry u 11 = 1 ∧ carry T 11 = 0) ∧
    (u 10 = 4 → eta = 0 →
      T 10 = 9 ∧ R 10 = 9 ∧ theta = 1 ∧ carry R (L-10) = phi ∧
      carry u 11 = 0 ∧ carry T 11 = 0) ∧
    (u 10 = 4 → eta = 1 →
      T 10 = 10 ∧ R 10 = theta ∧ carry R (L-10) = 0 ∧
      carry u 11 = 0 ∧ carry T 11 = 1) ∧
    (u 10 = 5 →
      T 10 = 11+eta ∧ R 10 = 2+2*eta+theta ∧ R 10 ≤ 5 ∧
      carry R (L-10) = 0 ∧ carry u 11 = 0 ∧ carry T 11 = 1)) ∧
      carry R (L-10) = Q 5 - 16 ∧
      (u 10 = 5 → Q 5 = 16) ∧
      (u 10 = 4 → eta = 1 → Q 5 = 16) ∧
      (Q 5 = 17 →
        eta = 0 ∧ theta = 1 ∧ phi = 1 ∧ T 10 = 9 ∧ R 10 = 9 ∧
        carry T 11 = 0 ∧
        ((u 10 = 4 ∧ carry u 11 = 0) ∨ (u 10 = 9 ∧ carry u 11 = 1))))
    ) ∧
    (Q 5 = 16 ∨ Q 5 = 17 → 21 ≤ L ∧ (Q 5 = 17 → 23 ≤ L)) ∧
    (Q 5 = 16 →
      let S := nextColumns Q L
      let Z := nextColumns S (L+1)
      let W := nextColumns Z (L+1)
      (
    W 0 = 9 ∧ (∀ i, i < L+1 → W i ≤ 9) ∧
      carry Q (L-6) = 0 ∧ carry S (L+1-7) = 1 ∧ carry Z (L+1-7) = 0 ∧
      carry Q (L-10) = 0 ∧ carry S (L+1-10) = 1 ∧ carry Z (L+1-10) = 0 ∧
      (Q 10 = 0 ∨ Q 10 = 1 ∨ Q 10 = 2 ∨ Q 10 = 4 ∨ Q 10 = 9) ∧
      (Q 10 = 2 → carry S (L+1-11) = 0 ∧ carry Z (L+1-11) = 0) ∧
      (Q 10 = 4 → carry S (L+1-11) = 1 ∧ carry Z (L+1-11) = 0) ∧
      (Q 10 = 9 → carry Q (L-11) = 0 ∧ carry S (L+1-11) = 1 ∧
        carry Z (L+1-11) = 0 ∧ S 10 = 9 ∧ Z 10 = 9 ∧ W 10 = 9 ∧
        carry Q 11 = 1 ∧ carry S 11 = 0 ∧ carry Z 11 = 1)
      ) ∧
      1 ≤ Q 10 ∧ (Q 10 = 1 ∨ Q 10 = 2 ∨ Q 10 = 4 ∨ Q 10 = 9) ∧
      (u 10 = 9 → Q 10 = 9) ∧
      (u 10 = 4 → eta = 0 → Q 10 = 9) ∧
      (u 10 = 4 → eta = 1 →
        Q 10 = 1+2*theta+phi ∧ (Q 10 = 1 ∨ Q 10 = 2 ∨ Q 10 = 4)) ∧
      (u 10 = 5 →
        Q 10 = 9 ∧ T 10 = 12 ∧ R 10 = 4 ∧
        eta = 1 ∧ theta = 0 ∧ phi = 0 ∧ carry R 11 = 0))
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 →
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    let eta := carry u (L-12)
    let theta := carry T (L-12)
    let phi := carry R (L-12)
    (
    (Q 11 = 0 ∨ Q 11 = 1 ∨ Q 11 = 2 ∨ Q 11 = 4 ∨ Q 11 = 9) ∧
    (Q 11 = 2 → carry S (L+1-(11+1)) = 0 ∧ carry Z (L+1-(11+1)) = 0) ∧
    (Q 11 = 4 → carry S (L+1-(11+1)) = 1 ∧ carry Z (L+1-(11+1)) = 0) ∧
    (Q 11 = 9 → carry Q (L-(11+1)) = 0 ∧ carry S (L+1-(11+1)) = 1 ∧
      carry Z (L+1-(11+1)) = 0 ∧ S 11 = 9 ∧ Z 11 = 9 ∧ W 11 = 9 ∧
      carry Q (11+1) = 1 ∧ carry S (11+1) = 0 ∧ carry Z (11+1) = 1)
    ) ∧ (
    u 11 = 10 ∧ (Q 11 = 2 ∨ Q 11 = 4 ∨ Q 11 = 9) ∧
    carry u 12 = 1 ∧ carry T 12 = 0 ∧ carry R 12 = 0 ∧
    ((eta = 0 ∧ T 11 = 0 ∧ phi = 0 ∧ R 11 = 1+theta ∧
        Q 11 = 2+2*theta ∧ (Q 11 = 2 ∨ Q 11 = 4)) ∨
     (eta = 1 ∧ theta = 1 ∧ phi = 1 ∧ T 11 = 1 ∧ R 11 = 4 ∧ Q 11 = 9))
    ) ∧
    (∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
      columnSum f F 11 = 4 ∧ columnSum a A 11 = 14 ∧ columnSum e E 11 = 4)
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 4 ∨ Q 11 = 9)
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 4 →
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    let eta := carry u (L-13)
    let theta := carry T (L-13)
    let phi := carry R (L-13)
    (
    (u 12=5 ∨ u 12=6) ∧
    (u 12=5 →
      T 12=11+eta ∧ R 12=2+2*eta+theta ∧ Q 12=4+4*eta+2*theta+phi ∧
      ((eta=0 ∧ ((theta=0 ∧ phi=1 ∧ Q 12=5) ∨
                  (theta=1 ∧ Q 12=6+phi ∧ (Q 12=6 ∨ Q 12=7)))) ∨
       (eta=1 ∧ theta=0 ∧ phi=1 ∧ T 12=12 ∧ R 12=4 ∧ Q 12=9))) ∧
    (u 12=6 →
      T 12=13+eta ∧ R 12=6+2*eta+theta ∧ Q 12=12+4*eta+2*theta+phi ∧
      ((eta=0 ∧ theta=1 ∧ Q 12=14+phi ∧ (Q 12=14 ∨ Q 12=15)) ∨
       (eta=1 ∧ theta=0 ∧ phi=0 ∧ T 12=14 ∧ R 12=8 ∧ Q 12=16)))
    ) ∧ (
    (Q 12=5 ∨ Q 12=6 ∨ Q 12=7 ∨ Q 12=9 ∨ Q 12=14 ∨ Q 12=15 ∨ Q 12=16) ∧
    (S 12=9 ∨ S 12=10 ∨ S 12=11 ∨ S 12=14) ∧ carry S (12+1)=1 ∧
    (Q 12=5 ∨ Q 12=14 → S 12=9 ∧ carry S (L+1-(12+1))=1 ∧
      Z 12=0 ∧ W 12=1+carry Z (L+1-(12+1)) ∧ carry Z (12+1)=0) ∧
    (Q 12=6 ∨ Q 12=15 → S 12=10 ∧ Z 12=1+carry S (L+1-(12+1)) ∧
      W 12=3+2*carry S (L+1-(12+1))+carry Z (L+1-(12+1)) ∧
      carry Z (12+1)=0) ∧
    (Q 12=7 ∨ Q 12=16 → S 12=11 ∧ Z 12=3+carry S (L+1-(12+1)) ∧
      W 12=7+2*carry S (L+1-(12+1))+carry Z (L+1-(12+1)) ∧
      carry S (L+1-(12+1))+carry Z (L+1-(12+1))≤1 ∧ carry Z (12+1)=0) ∧
    (Q 12=9 → carry Q (L-(12+1))=1 ∧ carry Q (L-12)=1 ∧
      carry Q (12+1)=0 ∧ S 12=14 ∧ carry S (L+1-(12+1))=0 ∧
      carry Z (L+1-(12+1))=0 ∧ Z 12=9 ∧ W 12=9 ∧ carry Z (12+1)=1)
    )
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 4 →
    u 13 ≤ u 12+5 ∧
    (∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
    (columnSum e E) 12 = (columnSum d L) 12+5 ∧
    carry (columnSum e E) (E-12) = 1 ∧ carry (columnSum e E) 13 = 1 ∧
    (columnSum d L) 13 ≤ (columnSum d L) 12+5 ∧
    ((columnSum d L) 12 = 5 →
      (((columnSum a A) 12 = 5 ∧ carry (columnSum a A) (A-12) = 0 ∧ carry (columnSum a A) 13 = 0 ∧
        (((columnSum f F) 12 = 1 ∧ carry (columnSum f F) (F-12) = 0 ∧ carry (columnSum f F) 13 = 0) ∨
         ((columnSum f F) 12 = 10 ∧ carry (columnSum f F) (F-12) = 1 ∧ carry (columnSum f F) 13 = 1))) ∨
       ((columnSum a A) 12 = 14 ∧ carry (columnSum a A) (A-12) = 1 ∧ carry (columnSum a A) 13 = 1 ∧
        (columnSum f F) 12 = 9 ∧ carry (columnSum f F) (F-12) = 1 ∧
        carry (columnSum f F) (F-13) = 1 ∧ carry (columnSum f F) 13 = 0))) ∧
    ((columnSum d L) 12 = 6 →
      (columnSum a A) 12 = 6 ∧ carry (columnSum a A) (A-12) = 0 ∧ carry (columnSum a A) 13 = 0 ∧
      (((columnSum f F) 12 = 2 ∧ carry (columnSum f F) (F-12) = 0 ∧ carry (columnSum f F) 13 = 0) ∨
       ((columnSum f F) 12 = 11 ∧ carry (columnSum f F) (F-12) = 1 ∧ carry (columnSum f F) 13 = 1))))
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 4 → Q 12 = 9 →
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    u 12=5 ∧ (
    u 13=9 ∧ T 13=9 ∧ R 13=9 ∧ Q 13=9 ∧
    carry u (L-(13+1))=1 ∧ carry T (L-(13+1))=0 ∧ carry R (L-(13+1))=1 ∧
    carry u (13+1)=0 ∧ carry T (13+1)=1 ∧ carry R (13+1)=0
    ) ∧ (
    carry Q (L-13)=1 ∧
    (Q 13=9 ∨ Q 13=10 ∨ Q 13=11 ∨ Q 13=14) ∧
    (S 13=0 ∨ S 13=1 ∨ S 13=4 ∨ S 13=9) ∧
    (Q 13=9 → carry Q (L-(13+1))=1 ∧ carry Q (13+1)=0 ∧
      S 13=9 ∧ carry S (L+1-(13+1))=0 ∧ Z 13=9 ∧
      carry Z (L+1-(13+1))=0 ∧ W 13=9 ∧ carry S (13+1)=1 ∧ carry Z (13+1)=1) ∧
    (Q 13=10 → carry Q (13+1)=1 ∧ S 13=0 ∧ carry S (13+1)=0 ∧
      Z 13=1+carry S (L+1-(13+1)) ∧
      W 13=3+2*carry S (L+1-(13+1))+carry Z (L+1-(13+1)) ∧ carry Z (13+1)=0) ∧
    (Q 13=11 → carry Q (13+1)=1 ∧ S 13=1 ∧ carry S (13+1)=0 ∧
      Z 13=3+carry S (L+1-(13+1)) ∧
      W 13=7+2*carry S (L+1-(13+1))+carry Z (L+1-(13+1)) ∧
      carry S (L+1-(13+1))+carry Z (L+1-(13+1))≤1 ∧ carry Z (13+1)=0) ∧
    (Q 13=14 → carry Q (13+1)=1 ∧ S 13=4 ∧ carry S (13+1)=0 ∧
      carry S (L+1-(13+1))=0 ∧ Z 13=9 ∧ carry Z (L+1-(13+1))=0 ∧
      W 13=9 ∧ carry Z (13+1)=1)
    ) ∧ (
    ∃ j, 14≤j ∧ j<L ∧ (Q j=10 ∨ Q j=11 ∨ Q j=14) ∧
      Q (j-1)=9 ∧ carry Q j=0 ∧ carry Q (L-(j-1))=1 ∧
      carry S j=1 ∧ carry S (L+1-j)=0 ∧
      carry Z j=1 ∧ carry Z (L+1-j)=0 ∧
      (∀ k, 13≤k → k<j → Q k=9)
    )
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5 = 16 → u 10 = 5 → Q 11 = 4 → Q 12 = 9 →
    ∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
    (columnSum e E) 13 = 8 ∧ carry (columnSum e E) (E-13) = 0 ∧ carry (columnSum e E) 14 = 0 ∧
    (columnSum a A) 13 = 3 ∧ carry (columnSum a A) (A-13) = 0 ∧ carry (columnSum a A) 14 = 0 ∧
    (((columnSum f F) 13 = 2 ∧ carry (columnSum f F) (F-13) = 0 ∧ carry (columnSum f F) 14 = 0) ∨
     ((columnSum f F) 13 = 11 ∧ carry (columnSum f F) (F-13) = 1 ∧ carry (columnSum f F) 14 = 1) ∨
     ((columnSum f F) 13 = 13 ∧ carry (columnSum f F) (F-13) = 1 ∧ carry (columnSum f F) 14 = 1))
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5=16 → u 10=5 → Q 11=4 → Q 12=9 →
    let eta := carry u (L-15)
    let theta := carry T (L-15)
    let phi := carry R (L-15)
    (
    (u 14=9 ∨ u 14=12 ∨ u 14=13 ∨ u 14=14) ∧ eta≤1 ∧ theta≤1 ∧ phi≤1 ∧
    ((u 14=9 ∧ T 14=9 ∧ R 14=9 ∧ Q 14=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧
        carry u 15=0 ∧ carry T 15=1 ∧ carry R 15=0) ∨
     (u 14=12 ∧ T 14=4 ∧ R 14=9 ∧ Q 14=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧
        carry u 15=1 ∧ carry T 15=0 ∧ carry R 15=0) ∨
     (u 14=13 ∧ T 14=6 ∧ R 14=14 ∧ Q 14=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧
        carry u 15=1 ∧ carry T 15=0 ∧ carry R 15=1) ∨
     (u 14=13 ∧ T 14=7 ∧ R 14=15 ∧ Q 14=10+phi ∧ eta=1 ∧ theta=0 ∧
        carry u 15=1 ∧ carry T 15=0 ∧ carry R 15=1) ∨
     (u 14=14 ∧ T 14=8 ∧ R 14=17 ∧ Q 14=14 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧
        carry u 15=1 ∧ carry T 15=0 ∧ carry R 15=1) ∨
     (u 14=14 ∧ T 14=9 ∧ R 14=9 ∧ Q 14=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧
        carry u 15=1 ∧ carry T 15=1 ∧ carry R 15=0))
    ) ∧
    (∀ (f a e : Nat → Nat) (F A E : Nat),
      Canonical (orbit 196 (t-3)) f F →
      Canonical (orbit 196 (t-2)) a A →
      Canonical (orbit 196 (t-1)) e E →
    (columnSum a A) 14≤13 ∧ 3≤(columnSum e E) 14 ∧ (columnSum e E) 14≤13 ∧
    ((columnSum d L) 14=9 → (columnSum e E) 14=10 ∧ carry (columnSum e E) (E-14)=1 ∧ carry (columnSum e E) 15=1 ∧
      (columnSum a A) 14=7 ∧ carry (columnSum a A) (A-14)=0 ∧ carry (columnSum a A) 15=0) ∧
    ((columnSum d L) 14=12 →
      ((columnSum e E) 14=4 ∧ carry (columnSum e E) (E-14)=0 ∧ carry (columnSum e E) 15=0 ∧
        (((columnSum a A) 14=1 ∧ carry (columnSum a A) (A-14)=0 ∧ carry (columnSum a A) 15=0) ∨ ((columnSum a A) 14=10 ∧ carry (columnSum a A) (A-14)=1 ∧ carry (columnSum a A) 15=1))) ∨
      ((columnSum e E) 14=13 ∧ carry (columnSum e E) (E-14)=1 ∧ carry (columnSum e E) 15=1 ∧ (columnSum a A) 14=9 ∧
        carry (columnSum a A) (A-14)=1 ∧ carry (columnSum a A) (A-15)=1 ∧ carry (columnSum a A) 15=0)) ∧
    ((columnSum d L) 14=13 → (columnSum e E) 14=5 ∧ carry (columnSum e E) (E-14)=0 ∧ carry (columnSum e E) 15=0 ∧
      (((columnSum a A) 14=2 ∧ carry (columnSum a A) (A-14)=0 ∧ carry (columnSum a A) 15=0) ∨ ((columnSum a A) 14=11 ∧ carry (columnSum a A) (A-14)=1 ∧ carry (columnSum a A) 15=1))) ∧
    ((columnSum d L) 14=14 → (columnSum e E) 14=6 ∧ carry (columnSum e E) (E-14)=0 ∧ carry (columnSum e E) 15=0 ∧
      (((columnSum a A) 14=3 ∧ carry (columnSum a A) (A-14)=0 ∧ carry (columnSum a A) 15=0) ∨ ((columnSum a A) 14=12 ∧ carry (columnSum a A) (A-14)=1 ∧ carry (columnSum a A) 15=1))) ∧
    ((columnSum f F) 13=2 →
    (((columnSum f F) 14+2=(columnSum a A) 14 ∧ carry (columnSum f F) (F-14)=0 ∧ carry (columnSum f F) 15=0 ∧
        ((columnSum f F) 14=9 → carry (columnSum f F) (F-15)=0)) ∨
     ((columnSum f F) 14=9 ∧ (columnSum a A) 14=12 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) (F-15)=1 ∧ carry (columnSum f F) 15=0) ∨
     ((columnSum f F) 14+3=(columnSum a A) 14+10 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) 15=1 ∧ 10≤(columnSum f F) 14))) ∧
    ((columnSum f F) 13=11 →
    (((columnSum f F) 14+2=(columnSum a A) 14 ∧ carry (columnSum f F) (F-14)=0 ∧ carry (columnSum f F) 15=0 ∧ (columnSum f F) 14≤8) ∨
     ((columnSum f F) 14=9 ∧ (columnSum a A) 14+1=2 ∧ carry (columnSum f F) (F-14)=0 ∧
        carry (columnSum f F) (F-15)=0 ∧ carry (columnSum f F) 15=1) ∨
     ((columnSum f F) 14=9 ∧ (columnSum a A) 14=2 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) (F-15)=1 ∧ carry (columnSum f F) 15=1) ∨
     ((columnSum f F) 14+2+1=(columnSum a A) 14+10 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) 15=1 ∧ 10≤(columnSum f F) 14))) ∧
    ((columnSum f F) 13=13 →
    (((columnSum f F) 14+4=(columnSum a A) 14 ∧ carry (columnSum f F) (F-14)=0 ∧ carry (columnSum f F) 15=0 ∧ (columnSum f F) 14≤8) ∨
     ((columnSum f F) 14=9 ∧ (columnSum a A) 14+1=4 ∧ carry (columnSum f F) (F-14)=0 ∧
        carry (columnSum f F) (F-15)=0 ∧ carry (columnSum f F) 15=1) ∨
     ((columnSum f F) 14=9 ∧ (columnSum a A) 14=4 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) (F-15)=1 ∧ carry (columnSum f F) 15=1) ∨
     ((columnSum f F) 14+4+1=(columnSum a A) 14+10 ∧ carry (columnSum f F) (F-14)=1 ∧
        carry (columnSum f F) 15=1 ∧ 10≤(columnSum f F) 14)))
    )
    )
    ) ∧ (
    let u := columnSum d L
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q 5=16 → u 10=5 → Q 11=4 → Q 12=9 → 31≤L
    ) := by
  have hparent := ElevenSixFourteenIncomingFiveFourNineFourteen.actual196_five_four_nine_incoming_fourteen
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  let u := columnSum d L
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  change carry u L = 0 at hcU
  change carry T L = 0 at hcT
  change carry R L = 0 at hcR
  change carry Q L = 1 at hcQ
  refine ⟨hparent,?_⟩
  dsimp only
  intro h16 hU10 hQ11 hQ12
  change Q 5=16 at h16
  change u 10=5 at hU10
  change Q 11=4 at hQ11
  change Q 12=9 at hQ12
  have hFirst := ElevenSixFourteenQSixteenFiveFourNineFirstExit.actual196_five_four_nine_first_exit_left_half
    t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal
  obtain ⟨hL29,j,hj14,_hjRight,hjHalf,_hjL,hExit,_hPrev,_hLow,_hBack,
    _hSL,_hSB,_hZL,_hZB,_hBefore⟩ := hFirst.2 h16 hU10 hQ11 hQ12
  by_cases hL31 : 31≤L
  · exact hL31
  · have hjFourteen : j=14 := near_width_exit_index L j hj14 hjHalf hL31
    have hExit14 : Q 14=10 ∨ Q 14=11 ∨ Q 14=14 := by
      simpa only [hjFourteen] using hExit
    have hbase := hparent.1.1
    have hIncoming := hbase.1
    have hFour := hIncoming.1
    have hAttachment := hFour.1.1.1
    have hTail := hbase.2 h16 hU10 hQ11 hQ12
    obtain ⟨_hU13,_hT13,_hR13,hQ13,_hUB14,_hTB14,_hRB14,_hUL14,hTL14,_hRL14⟩ := hTail.2.1
    change carry T 14=1 at hTL14
    have hCurrent := (hparent.2 h16 hU10 hQ11 hQ12).1
    obtain ⟨_hUCover,_hEtaBound,_hThetaBound,_hPhiBound,hCases14⟩ := hCurrent
    have hExitTheta : carry T (L-15)=0 := by
      rcases hCases14 with h | h | h | h | h | h
      · obtain ⟨_hU,_hT,_hR,hQ,_hEta,_hTheta,_hPhi,_hUL,_hTL,_hRL⟩ := h
        change Q 14=9 at hQ
        exact False.elim (nine_not_exit (Q 14) hExit14 hQ)
      · obtain ⟨_hU,_hT,_hR,hQ,_hEta,_hTheta,_hPhi,_hUL,_hTL,_hRL⟩ := h
        change Q 14=9 at hQ
        exact False.elim (nine_not_exit (Q 14) hExit14 hQ)
      · obtain ⟨_hU,_hT,_hR,hQ,_hEta,_hTheta,_hPhi,_hUL,_hTL,_hRL⟩ := h
        change Q 14=9 at hQ
        exact False.elim (nine_not_exit (Q 14) hExit14 hQ)
      · obtain ⟨_hU,_hT,_hR,_hQ,_hEta,hTheta,_hUL,_hTL,_hRL⟩ := h
        exact hTheta
      · obtain ⟨_hU,_hT,_hR,_hQ,_hEta,hTheta,_hPhi,_hUL,_hTL,_hRL⟩ := h
        exact hTheta
      · obtain ⟨_hU,_hT,_hR,hQ,_hEta,_hTheta,_hPhi,_hUL,_hTL,_hRL⟩ := h
        change Q 14=9 at hQ
        exact False.elim (nine_not_exit (Q 14) hExit14 hQ)
    have hL30 : L=30 := by
      apply near_width_is_thirty L hL29 hL31
      intro hEq29
      have hIndex : L-15=14 := width_twenty_nine_back_index L hEq29
      rw [hIndex] at hExitTheta
      exact zero_one_collision (carry T 14) hExitTheta hTL14
    have hQ14 : Q 14=11 := by
      have hIndex : L-15=15 := width_thirty_back_index L hL30
      rcases hCases14 with h | h | h | h | h | h
      · obtain ⟨_hU,_hT,_hR,hQ,_hEta,_hTheta,_hPhi,_hUL,_hTL,_hRL⟩ := h
        change Q 14=9 at hQ
        exact False.elim (nine_not_exit (Q 14) hExit14 hQ)
      · obtain ⟨_hU,_hT,_hR,hQ,_hEta,_hTheta,_hPhi,_hUL,_hTL,_hRL⟩ := h
        change Q 14=9 at hQ
        exact False.elim (nine_not_exit (Q 14) hExit14 hQ)
      · obtain ⟨_hU,_hT,_hR,hQ,_hEta,_hTheta,_hPhi,_hUL,_hTL,_hRL⟩ := h
        change Q 14=9 at hQ
        exact False.elim (nine_not_exit (Q 14) hExit14 hQ)
      · obtain ⟨_hU,_hT,_hR,hQ,_hEta,_hTheta,_hUL,_hTL,hRL⟩ := h
        change Q 14=10+carry R (L-15) at hQ
        rw [hIndex,hRL] at hQ
        exact hQ
      · obtain ⟨_hU,_hT,_hR,_hQ,hEta,_hTheta,_hPhi,hUL,_hTL,_hRL⟩ := h
        change carry u (L-15)=0 at hEta
        change carry u 15=1 at hUL
        rw [hIndex] at hEta
        exact False.elim (zero_one_collision (carry u 15) hEta hUL)
      · obtain ⟨_hU,_hT,_hR,hQ,_hEta,_hTheta,_hPhi,_hUL,_hTL,_hRL⟩ := h
        change Q 14=9 at hQ
        exact False.elim (nine_not_exit (Q 14) hExit14 hQ)
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    change carry S (L+1) = 0 at hcS
    change carry Z (L+1) = 0 at hcZ
    let W := nextColumns Z (L+1)
    have hu : Admissible L u :=
      NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
    have wU : nextWidth u L=L := by simp [nextWidth,hcU]
    have wT : nextWidth T L=L := by simp [nextWidth,hcT]
    have wR : nextWidth R L=L := by simp [nextWidth,hcR]
    have hTAdm : Admissible L T := by
      simpa only [wU] using NormalizationBridge.admissible_next u L hu
    have hRAdm : Admissible L R := by
      simpa only [wT] using NormalizationBridge.admissible_next T L hTAdm
    have hQAdm : Admissible L Q := by
      simpa only [wR] using NormalizationBridge.admissible_next R L hRAdm
    have hGeneric := (hAttachment.2.2 h16).1
    have hSmall : ∀ k, k<L+1 → W k≤9 := hGeneric.2.1
    obtain ⟨hQB13,_hCover13,_hSCover13,hNine13,_hTen13,_hEleven13,_hFourteen13⟩ := hTail.2.2.1
    obtain ⟨_hQB14,hQL14,_hS13,hSB14,_hZ13,hZB14,_hW13,hSL14,hZL14⟩ := hNine13 hQ13
    have hPositions := width_thirty_positions L hL30
    have hMirror14 := Q1127161716MirroredNineTailStep.growth_two_nongrowths_mirrored_nine_tail_step
      Q L 14 hQAdm (by decide) hPositions.1 hcQ hcS hcZ
      hQ13 hQL14 hQB13 hSL14 hSB14 hZL14 hZB14 (hSmall 14 hPositions.2.1)
    obtain ⟨hQL15,_hS14,hSL15,_hZ14,_hW14,_hNextBits,hZL15⟩ :=
      hMirror14.2.2.2.2.2.1 hQ14
    change carry Q 15=1 at hQL15
    change carry S 15=0 at hSL15
    change carry Z 15=0 at hZL15
    exfalso
    exact width_thirty_center_eleven_excluded Q L hL30 hQAdm hcQ hcS hcZ hQ14
      hQL15 hSL15 hZL15 (hSmall 15 hPositions.2.2)

end P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineWidthThirtyOne

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineWidthThirtyOne.actual196_five_four_nine_width_thirty_one
