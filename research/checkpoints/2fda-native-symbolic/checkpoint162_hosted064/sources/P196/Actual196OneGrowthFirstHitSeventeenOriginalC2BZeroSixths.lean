import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroIncoming

/-!
The original b=0 C2 source has only three remaining sixth-column prefixes.
This uses the SAME downstream maps and the original exclusion of the
intermediate fifth coefficient 9. It does not assume a new entrance,
time bound, width bound, or whole-word condition.

The earlier genuine growing witness from BZeroIncoming is retained.
The b=1 alternatives and every other original incoming mode are unchanged.
The fifteen excluded sixth roots are consumed through the existing source
record, without repeating their finite inverse checks.
The four private frame utilities are attributed copies from source
3a4e57774bf8013aa20af539151d3597345985fd, with zero new credit.
Every numerical reverse index is normalized explicitly at the use site.
This source is unexecuted and supplies no native acceptance claim.
-/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSixths

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196OneGrowthFirstHitPreimage
open Actual196OneGrowthFirstHitSeventeenRestriction
open Actual196OneGrowthFirstHitSeventeenWordCoupling
open Actual196OneGrowthFirstHitSeventeenOriginalC2GrowingExclusion
open Actual196OneGrowthFirstHitSeventeenOriginalC2NongrowingFifths
open Actual196OneGrowthFirstHitSeventeenOriginalC2SourceRestriction
open Actual196OneGrowthFirstHitSeventeenOriginalC2SixthRestriction
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem prefix_four_frame
    (q : Nat → Nat) (a b c d : Nat)
    (hp : wordPrefix q 4 = [a,b,c,d]) :
    q 2 = c ∧ q 3 = d ∧
    DecimalDigits.carry q 3 =
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)) ∧
    DecimalDigits.carry q 4 =
      SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))) := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 0 = a at h0
  change q 1 = b at h1
  change q 2 = c at h2
  change q 3 = d at h3
  have hc3 : DecimalDigits.carry q 3 =
      SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0)) := by
    change (q 2+(q 1+(q 0+0)/10)/10)/10 = _
    rw [h0,h1,h2]
    rfl
  have hc4 : DecimalDigits.carry q 4 =
      SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))) := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3) = _
    rw [h3,hc3]
  exact ⟨h2,h3,hc3,hc4⟩


private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm


private theorem growing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he


private theorem nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

private theorem terminal_reverse_five_one
    (j Y B V U Q a b c e f g h : Nat)
    (hj : j<2) (ha : a<2) (hb : b<2) (hc : c<2)
    (hf : f<2) (hg : g<2)
    (hza : SevenColumn.carry (9+j) a=1)
    (hY : Y=SevenColumn.lowDigit (9+j) 1+SevenColumn.lowDigit (9+j) a)
    (hB : B=SevenColumn.lowDigit Y 0+SevenColumn.lowDigit Y b)
    (hV : V=SevenColumn.lowDigit B 1+SevenColumn.lowDigit B c)
    (hVe : SevenColumn.carry V f=e)
    (hU : U=SevenColumn.lowDigit V 0+SevenColumn.lowDigit 2 e)
    (hUg : SevenColumn.carry U g=0)
    (hQ : Q=SevenColumn.lowDigit U 1+SevenColumn.lowDigit U g)
    (hQh : SevenColumn.carry Q h=0)
    (hUne : U≠9) : a=1 := by
  by_cases ha1 : a=1
  · exact ha1
  have ha0 : a=0 := by omega
  have hj1 : j=1 := by
    by_cases hne : j=1
    · exact hne
    have hj0 : j=0 := by omega
    simp only [hj0,ha0,SevenColumn.carry] at hza
    omega
  have hY1 : Y=1 := by
    simpa only [hj1,ha0,SevenColumn.lowDigit] using hY
  have hB2 : B=2+b := by
    simp only [hY1,SevenColumn.lowDigit] at hB
    omega
  have hV5 : V=5+2*b+c := by
    simp only [SevenColumn.lowDigit] at hV
    omega
  have hV8 : V≤8 := by omega
  have he0 : e=0 := by
    simp only [SevenColumn.carry] at hVe
    omega
  have hU7 : 7≤U := by
    simp only [he0,SevenColumn.lowDigit] at hU
    omega
  have hU9 : U≤9 := by
    simp only [SevenColumn.carry] at hUg
    omega
  have hU8 : U≤8 := by omega
  have hQ15 : 15≤Q := by
    simp only [SevenColumn.lowDigit] at hQ
    omega
  simp only [SevenColumn.carry] at hQh
  omega

private theorem bzero_sixth_scalar
    (j x m t z zt y yt beta b bt gamma Y B V U e g : Nat)
    (hj : j<2) (hx : x≤18) (ht : t<2)
    (hzt : zt<2) (hyt : yt<2) (hbt : bt<2) (he : e<2)
    (hxm : SevenColumn.carry x t=m)
    (hsz : z=SevenColumn.lowDigit x 1+SevenColumn.lowDigit (11+j) m)
    (hzc : SevenColumn.carry z zt=1)
    (hzy : y=SevenColumn.lowDigit z 1+SevenColumn.lowDigit z zt)
    (hyb : SevenColumn.carry y yt=beta)
    (hybval : b=SevenColumn.lowDigit y 0+SevenColumn.lowDigit y yt)
    (hbc : SevenColumn.carry b bt=gamma)
    (hY : Y=2*j)
    (hB : B=SevenColumn.lowDigit Y 0+SevenColumn.lowDigit Y beta)
    (hV : V=SevenColumn.lowDigit B 1+SevenColumn.lowDigit B gamma)
    (hU : U=SevenColumn.lowDigit V 0+SevenColumn.lowDigit 2 e)
    (hUg : SevenColumn.carry U g=0) :
    (j=0 ∧ (x=7 ∨ x=8 ∨ x=16 ∨ x=17 ∨ x=18)) ∨
    (j=1 ∧ (x=8 ∨ x=17 ∨ x=18)) := by
  have hz9 : 9≤z := by
    simp only [SevenColumn.carry] at hzc
    omega
  have hjcases : j=0 ∨ j=1 := by omega
  rcases hjcases with hj0 | hj1
  · left
    refine ⟨hj0,?_⟩
    simp only [hj0,SevenColumn.carry,SevenColumn.lowDigit] at hxm hsz
    omega
  · have hz11 : 11≤z := by
      by_cases hsmall : 11≤z
      · exact hsmall
      have hzcase : z=9 ∨ z=10 := by omega
      have hy2 : y≤2 := by
        rcases hzcase with hz9eq | hz10
        · have hzt1 : zt=1 := by
            simp only [hz9eq,SevenColumn.carry] at hzc
            omega
          simp only [hz9eq,hzt1,SevenColumn.lowDigit] at hzy
          omega
        · simp only [hz10,SevenColumn.lowDigit] at hzy
          omega
      have hbeta0 : beta=0 := by
        simp only [SevenColumn.carry] at hyb
        omega
      have hb5 : b≤5 := by
        simp only [SevenColumn.lowDigit] at hybval
        omega
      have hgamma0 : gamma=0 := by
        simp only [SevenColumn.carry] at hbc
        omega
      have hY2 : Y=2 := by omega
      have hB4 : B=4 := by
        simpa only [hY2,hbeta0,SevenColumn.lowDigit] using hB
      have hV9 : V=9 := by
        simpa only [hB4,hgamma0,SevenColumn.lowDigit] using hV
      have hU11 : 11≤U := by
        simp only [hV9,SevenColumn.lowDigit] at hU
        omega
      simp only [SevenColumn.carry] at hUg
      omega
    right
    refine ⟨hj1,?_⟩
    simp only [hj1,SevenColumn.carry,SevenColumn.lowDigit] at hxm hsz
    omega

def BZeroSixthCases (j x : Nat) : Prop :=
  (j=0 ∧ (x=7 ∨ x=8)) ∨ (j=1 ∧ x=8)


private theorem original_bzero_sixth_from_maps
    (K V J j : Nat) (hK : 9≤K) (hKV : K+1=V) (hVJ : V+1=J)
    (hj : j<2)
    (w z y b v u q r : Nat → Nat)
    (hw : Admissible K w) (hz : Admissible V z)
    (hy : Admissible V y) (hb : Admissible V b)
    (hv : Admissible V v) (hu : Admissible J u) (hq : Admissible J q)
    (hwp : wordPrefix w 5=[10,4,5,7,11+j])
    (hzp : wordPrefix z 5=[1,5,9,12,9+j])
    (hyp : wordPrefix y 4=[2,11,9,5])
    (hbp : wordPrefix b 4=[5,2,9,11])
    (hvp : wordPrefix v 4=[10,5,9,2])
    (hup : wordPrefix u 4=[1,6,14,11])
    (hqp : wordPrefix q 4=[2,13,9,q 3])
    (hqsmall : q 3≤3) (hrsmall : r 3≤7)
    (hwc5 : DecimalDigits.carry w 5=1)
    (hzrev4 : DecimalDigits.carry z (V-4)=1)
    (hwg : DecimalDigits.carry w K=1)
    (hzn : DecimalDigits.carry z V=0)
    (hyn : DecimalDigits.carry y V=0)
    (hbn : DecimalDigits.carry b V=0)
    (hvg : DecimalDigits.carry v V=1)
    (hun : DecimalDigits.carry u J=0)
    (hqn : DecimalDigits.carry q J=0)
    (hwz : ∀ i, i<V → nextColumns w K i=z i)
    (hzy : ∀ i, i<V → nextColumns z V i=y i)
    (hyb : ∀ i, i<V → nextColumns y V i=b i)
    (hbv : ∀ i, i<V → nextColumns b V i=v i)
    (hvu : ∀ i, i<J → nextColumns v V i=u i)
    (huq : ∀ i, i<J → nextColumns u J i=q i)
    (hqr : ∀ i, i<J → nextColumns q J i=r i)
    (hune : u 4≠9)
    (hnot : wordPrefix w 6 ∉
      Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots) :
    BZeroSixthCases j (w 5) := by
  have hzp4 : wordPrefix z 4=[1,5,9,12] := by
    have h := congrArg (fun p : List Nat => p.take 4) hzp
    change wordPrefix z 4=[1,5,9,12] at h
    exact h
  have hz4 := congrArg (fun p : List Nat => p.getD 4 0) hzp
  change z 4=9+j at hz4
  have hw4 := congrArg (fun p : List Nat => p.getD 4 0) hwp
  change w 4=11+j at hw4
  obtain ⟨_hz2,_hz3,_hzc3,hzc4⟩ := prefix_four_frame z 1 5 9 12 hzp4
  obtain ⟨_hy2,_hy3,_hyc3,hyc4⟩ := prefix_four_frame y 2 11 9 5 hyp
  obtain ⟨_hb2,_hb3,_hbc3,hbc4⟩ := prefix_four_frame b 5 2 9 11 hbp
  obtain ⟨_hv2,hv3,_hvc3,hvc4⟩ := prefix_four_frame v 10 5 9 2 hvp
  obtain ⟨_hu2,hu3,huc3,huc4⟩ := prefix_four_frame u 1 6 14 11 hup
  obtain ⟨_hq2,_hq3,hqc3,_hqc4⟩ := prefix_four_frame q 2 13 9 (q 3) hqp
  change DecimalDigits.carry z 4=1 at hzc4
  change DecimalDigits.carry y 4=0 at hyc4
  change DecimalDigits.carry b 4=1 at hbc4
  change DecimalDigits.carry v 4=0 at hvc4
  change DecimalDigits.carry u 3=1 at huc3
  change DecimalDigits.carry u 4=1 at huc4
  change DecimalDigits.carry q 3=1 at hqc3
  have hwr6 := DecimalDigits.carry_bounded w K hw.2.2.1 (K-6) (by omega)
  have hzr5 := DecimalDigits.carry_bounded z V hz.2.2.1 (V-5) (by omega)
  have hzr6 := DecimalDigits.carry_bounded z V hz.2.2.1 (V-6) (by omega)
  have hyr5 := DecimalDigits.carry_bounded y V hy.2.2.1 (V-5) (by omega)
  have hyr6 := DecimalDigits.carry_bounded y V hy.2.2.1 (V-6) (by omega)
  have hbr5 := DecimalDigits.carry_bounded b V hb.2.2.1 (V-5) (by omega)
  have hbr6 := DecimalDigits.carry_bounded b V hb.2.2.1 (V-6) (by omega)
  have hvr4 := DecimalDigits.carry_bounded v V hv.2.2.1 (V-4) (by omega)
  have hvr5 := DecimalDigits.carry_bounded v V hv.2.2.1 (V-5) (by omega)
  have hur4 := DecimalDigits.carry_bounded u J hu.2.2.1 (J-4) (by omega)
  have hur5 := DecimalDigits.carry_bounded u J hu.2.2.1 (J-5) (by omega)
  have hqr4 := DecimalDigits.carry_bounded q J hq.2.2.1 (J-4) (by omega)
  have huo3 := nongrowing_emission u J 3 hu (by omega) hun
  change nextColumns u J 3=SevenColumn.lowDigit (u 3) (DecimalDigits.carry u 3)+
    SevenColumn.lowDigit (u 3) (DecimalDigits.carry u (J-4)) at huo3
  rw [huq 3 (by omega),hu3,huc3] at huo3
  have hq3 : q 3=3 := by
    simp only [SevenColumn.lowDigit] at huo3
    omega
  have hurev4 : DecimalDigits.carry u (J-4)=0 := by
    simp only [SevenColumn.lowDigit] at huo3
    omega
  have hqo3 := nongrowing_emission q J 3 hq (by omega) hqn
  change nextColumns q J 3=SevenColumn.lowDigit (q 3) (DecimalDigits.carry q 3)+
    SevenColumn.lowDigit (q 3) (DecimalDigits.carry q (J-4)) at hqo3
  rw [hqr 3 (by omega),hq3,hqc3] at hqo3
  have hqrev4 : DecimalDigits.carry q (J-4)=0 := by
    simp only [SevenColumn.lowDigit] at hqo3
    omega
  have hzt4 := reverse_frame z V 4 hz (by omega)
  change SevenColumn.carry (z 4) (DecimalDigits.carry z (V-5))=
    DecimalDigits.carry z (V-4) at hzt4
  rw [hz4,hzrev4] at hzt4
  have hvt4 := reverse_frame v V 4 hv (by omega)
  change SevenColumn.carry (v 4) (DecimalDigits.carry v (V-5))=
    DecimalDigits.carry v (V-4) at hvt4
  have hut4 := reverse_frame u J 4 hu (by omega)
  change SevenColumn.carry (u 4) (DecimalDigits.carry u (J-5))=
    DecimalDigits.carry u (J-4) at hut4
  rw [hurev4] at hut4
  have hqt4 := reverse_frame q J 4 hq (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (J-5))=
    DecimalDigits.carry q (J-4) at hqt4
  rw [hqrev4] at hqt4
  have hzo4 := nongrowing_emission z V 4 hz (by omega) hzn
  change nextColumns z V 4=SevenColumn.lowDigit (z 4) (DecimalDigits.carry z 4)+
    SevenColumn.lowDigit (z 4) (DecimalDigits.carry z (V-5)) at hzo4
  rw [hzy 4 (by omega),hz4,hzc4] at hzo4
  have hyo4 := nongrowing_emission y V 4 hy (by omega) hyn
  change nextColumns y V 4=SevenColumn.lowDigit (y 4) (DecimalDigits.carry y 4)+
    SevenColumn.lowDigit (y 4) (DecimalDigits.carry y (V-5)) at hyo4
  rw [hyb 4 (by omega),hyc4] at hyo4
  have hbo4 := nongrowing_emission b V 4 hb (by omega) hbn
  change nextColumns b V 4=SevenColumn.lowDigit (b 4) (DecimalDigits.carry b 4)+
    SevenColumn.lowDigit (b 4) (DecimalDigits.carry b (V-5)) at hbo4
  rw [hbv 4 (by omega),hbc4] at hbo4
  have hvo4 := growing_emission v V 4 hv (by omega) (by decide) hvg
  change nextColumns v V 4=SevenColumn.lowDigit (v 4) (DecimalDigits.carry v 4)+
    SevenColumn.lowDigit (v 3) (DecimalDigits.carry v (V-4)) at hvo4
  rw [hvu 4 (by omega),hvc4,hv3] at hvo4
  have huo4 := nongrowing_emission u J 4 hu (by omega) hun
  change nextColumns u J 4=SevenColumn.lowDigit (u 4) (DecimalDigits.carry u 4)+
    SevenColumn.lowDigit (u 4) (DecimalDigits.carry u (J-5)) at huo4
  rw [huq 4 (by omega),huc4] at huo4
  have hzrev5 : DecimalDigits.carry z (V-5)=1 :=
    terminal_reverse_five_one j (y 4) (b 4) (v 4) (u 4) (q 4)
      (DecimalDigits.carry z (V-5)) (DecimalDigits.carry y (V-5))
      (DecimalDigits.carry b (V-5)) (DecimalDigits.carry v (V-4))
      (DecimalDigits.carry v (V-5)) (DecimalDigits.carry u (J-5))
      (DecimalDigits.carry q (J-5))
      hj (by omega) (by omega) (by omega) (by omega) (by omega)
      hzt4 hzo4 hyo4 hbo4 hvt4 hvo4 hut4 huo4 hqt4 hune
  have hy4 : y 4=2*j := by
    have hjcases : j=0 ∨ j=1 := by omega
    rcases hjcases with hj0 | hj1
    · simpa only [hj0,hzrev5,SevenColumn.lowDigit] using hzo4
    · simpa only [hj1,hzrev5,SevenColumn.lowDigit] using hzo4
  have hzc5 : DecimalDigits.carry z 5=1 := by
    change (z 4+DecimalDigits.carry z 4)/10=1
    rw [hz4,hzc4]
    omega
  have hyc5 : DecimalDigits.carry y 5=0 := by
    change (y 4+DecimalDigits.carry y 4)/10=0
    rw [hy4,hyc4]
    omega
  have hwt5 := reverse_frame w K 5 hw (by omega)
  change SevenColumn.carry (w 5) (DecimalDigits.carry w (K-6))=
    DecimalDigits.carry w (K-5) at hwt5
  have hzt5 := reverse_frame z V 5 hz (by omega)
  change SevenColumn.carry (z 5) (DecimalDigits.carry z (V-6))=
    DecimalDigits.carry z (V-5) at hzt5
  rw [hzrev5] at hzt5
  have hyt5 := reverse_frame y V 5 hy (by omega)
  change SevenColumn.carry (y 5) (DecimalDigits.carry y (V-6))=
    DecimalDigits.carry y (V-5) at hyt5
  have hbt5 := reverse_frame b V 5 hb (by omega)
  change SevenColumn.carry (b 5) (DecimalDigits.carry b (V-6))=
    DecimalDigits.carry b (V-5) at hbt5
  have hwo5 := growing_emission w K 5 hw (by omega) (by decide) hwg
  change nextColumns w K 5=SevenColumn.lowDigit (w 5) (DecimalDigits.carry w 5)+
    SevenColumn.lowDigit (w 4) (DecimalDigits.carry w (K-5)) at hwo5
  rw [hwz 5 (by omega),hwc5,hw4] at hwo5
  have hzo5 := nongrowing_emission z V 5 hz (by omega) hzn
  change nextColumns z V 5=SevenColumn.lowDigit (z 5) (DecimalDigits.carry z 5)+
    SevenColumn.lowDigit (z 5) (DecimalDigits.carry z (V-6)) at hzo5
  rw [hzy 5 (by omega),hzc5] at hzo5
  have hyo5 := nongrowing_emission y V 5 hy (by omega) hyn
  change nextColumns y V 5=SevenColumn.lowDigit (y 5) (DecimalDigits.carry y 5)+
    SevenColumn.lowDigit (y 5) (DecimalDigits.carry y (V-6)) at hyo5
  rw [hyb 5 (by omega),hyc5] at hyo5
  have hcases := bzero_sixth_scalar
    j (w 5) (DecimalDigits.carry w (K-5)) (DecimalDigits.carry w (K-6))
    (z 5) (DecimalDigits.carry z (V-6)) (y 5) (DecimalDigits.carry y (V-6))
    (DecimalDigits.carry y (V-5)) (b 5) (DecimalDigits.carry b (V-6))
    (DecimalDigits.carry b (V-5)) (y 4) (b 4) (v 4) (u 4)
    (DecimalDigits.carry v (V-4)) (DecimalDigits.carry u (J-5))
    hj (hw.2.2.1 5 (by omega)) (by omega) (by omega) (by omega)
    (by omega) (by omega) hwt5 hwo5 hzt5 hzo5 hyt5 hyo5 hbt5 hy4
    hyo4 hbo4 hvo4 hut4
  have hprefix : wordPrefix w 6=[10,4,5,7,11+j,w 5] := by
    have h := congrArg (fun p : List Nat => p++[w 5]) hwp
    change wordPrefix w 6=[10,4,5,7,11+j,w 5] at h
    exact h
  rw [hprefix] at hnot
  rcases hcases with ⟨hj0,hx⟩ | ⟨hj1,hx⟩
  · rcases hx with h7 | h8 | h16 | h17 | h18
    · exact Or.inl ⟨hj0,Or.inl h7⟩
    · exact Or.inl ⟨hj0,Or.inr h8⟩
    · exact False.elim (hnot (by
        simp only [hj0,h16,Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots]
        decide))
    · exact False.elim (hnot (by
        simp only [hj0,h17,Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots]
        decide))
    · exact False.elim (hnot (by
        simp only [hj0,h18,Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots]
        decide))
  · rcases hx with h8 | h17 | h18
    · exact Or.inr ⟨hj1,h8⟩
    · exact False.elim (hnot (by
        simp only [hj1,h17,Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots]
        decide))
    · exact False.elim (hnot (by
        simp only [hj1,h18,Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots]
        decide))

def C2TerminalBZeroSixthSource (t V j : Nat) (z : Nat → Nat) : Prop :=
  ∃ digits K a b c n m,
    Canonical (orbit 196 (t-1)) digits K ∧
    a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧ m<2 ∧ 5≤K ∧ K+1=V ∧
    nextWidth (columnSum digits K) K=V ∧
    (∀ i, i<V → nextColumns (columnSum digits K) K i=columnSum z V i) ∧
    DecimalDigits.carry (columnSum digits K) K=1 ∧
    wordPrefix (columnSum digits K) 5=
      [10,4+9*a,5+9*b,7+9*c,2+j+9*n] ∧
    a=0 ∧ (b=0 → c=0 ∧ n=1) ∧
    DecimalDigits.carry (columnSum digits K) 1=1 ∧
    DecimalDigits.carry (columnSum digits K) 2=a ∧
    DecimalDigits.carry (columnSum digits K) 3=b ∧
    DecimalDigits.carry (columnSum digits K) 4=c ∧
    DecimalDigits.carry (columnSum digits K) 5=n ∧
    DecimalDigits.carry (columnSum digits K) (K-1)=a ∧
    DecimalDigits.carry (columnSum digits K) (K-2)=b ∧
    DecimalDigits.carry (columnSum digits K) (K-3)=c ∧
    DecimalDigits.carry (columnSum digits K) (K-4)=n ∧
    DecimalDigits.carry (columnSum digits K) (K-5)=m ∧
    SevenColumn.carry (columnSum digits K 4) m=n ∧
    9≤K ∧
    wordPrefix (columnSum digits K) 6 ∉
      Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots ∧
    (b=0 → BZeroGrowingEarlier (t-1) K j digits) ∧
    (b=0 → BZeroSixthCases j (columnSum digits K 5))

def OriginalC2BZeroSixthHistory (t V : Nat) (v : Nat → Nat) : Prop :=
  OriginalC2NongrowingHistory (t-8) V v ∧
  ∃ b y z j, j<2 ∧
    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧
    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧
    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧
    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧
    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧
    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧
    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧
    C2TerminalBZeroSixthSource (t-11) V j z

theorem refine_original_c2_bzero_sixths
    (t L s J V : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalLowC2Attachment t L s J V p e f a h r q u v)
    (hpg : DecimalDigits.carry (columnSum p L) L=1)
    (hword : LowGrowthWord (nextColumns (columnSum p L) L) (L+1))
    (old : OriginalC2BZeroRestrictedHistory t V v) :
    OriginalC2BZeroSixthHistory t V v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := old
  obtain ⟨digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier⟩ := hsource
  refine ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,?_⟩
  intro hb0
  have hcn := hbc hb0
  have hshape : wordPrefix (columnSum digits K) 5=[10,4,5,7,11+j] := by
    simpa only [ha0,hb0,hcn.1,hcn.2,Nat.mul_zero,Nat.mul_one,Nat.add_zero,
      show 2+j+9=11+j by omega] using hs
  have hwc5 : DecimalDigits.carry (columnSum digits K) 5=1 := by
    simpa only [hcn.2] using hl5
  have hune := original_c2_u_fifth_not_nine
    t L s J V p e f a h r q u v history hpg hword
  exact original_bzero_sixth_from_maps K V J j hK9 hKV history.fourth_step hj
    (columnSum digits K) (columnSum z V) (columnSum y V) (columnSum bd V)
    (columnSum v V) (columnSum u J) (columnSum q J) (columnSum r J)
    (canonical_admissible _ _ _ hd)
    (canonical_admissible _ _ _ hz.1)
    (canonical_admissible _ _ _ hy.1)
    (canonical_admissible _ _ _ hbd.1)
    (canonical_admissible _ _ _ history.fourth)
    (canonical_admissible _ _ _ history.third)
    (canonical_admissible _ _ _ history.second)
    hshape hzp hy.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.1
    history.fourth_prefix history.third_prefix history.second_prefix
    history.second_small history.first_small hwc5 hzr hg
    hz.2.2.2.2.1 hy.2.2.2.2.1 hbd.2.2.2.2.1
    history.fourth_mode history.third_mode history.second_mode
    hcols hz.2.2.2.1 hy.2.2.2.1 hbd.2.2.2.1
    history.fourth_columns history.third_columns history.second_columns
    hune hnot

theorem original_c2_bzero_sixths_preserves_history
    (t V : Nat) (v : Nat → Nat)
    (history : OriginalC2BZeroSixthHistory t V v) :
    OriginalC2BZeroRestrictedHistory t V v := by
  obtain ⟨hng,b,y,z,j,hj,hb,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := history
  obtain ⟨digits,K,a,bits,c,n,m,hd,ha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,_hsixth⟩ := hsource
  exact ⟨hng,b,y,z,j,hj,hb,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,a,bits,c,n,m,hd,ha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,hearlier⟩

structure IncomingSeventeenC2BZeroSixths
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenC2BZeroRestricted t W L K g d p
  original_c2 : GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →
      OriginalC2BZeroSixthHistory (t-2) V v

theorem incoming_seventeen_c2_bzero_sixths
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BZeroRestricted t W L K g d p) :
    IncomingSeventeenC2BZeroSixths t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s J V e f a h r q u v history
  have hwordOld : IncomingSeventeenWordCoupled t W L K g d p :=
    old.previous.previous.previous.previous
  have hbase : IncomingSeventeenRestricted t W L K g d p :=
    hwordOld.previous.previous.previous.previous
  have hcurrent : IncomingPredecessor t W L g d p K :=
    hbase.previous.previous.previous.previous.previous.previous.previous.previous
  have hword : LowGrowthWord (nextColumns (columnSum p K) K) (K+1) := by
    rw [hg.width]
    exact hcurrent.complete_source_language
  exact refine_original_c2_bzero_sixths
    (t-2) K s J V p e f a h r q u v history hg.mode hword
    (old.original_c2 hg s J V e f a h r q u v history)

theorem first_hit_k1_c2_bzero_sixths
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BZeroSixths t W L K g d p := by
  obtain ⟨p,K,old⟩ := first_hit_k1_c2_bzero_restricted t W L g d hseg
  exact ⟨p,K,incoming_seventeen_c2_bzero_sixths t W L K g d p old⟩

#print axioms refine_original_c2_bzero_sixths
#print axioms original_c2_bzero_sixths_preserves_history
#print axioms incoming_seventeen_c2_bzero_sixths
#print axioms first_hit_k1_c2_bzero_sixths

end Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSixths
