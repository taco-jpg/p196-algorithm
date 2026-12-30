import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSixths

/-!
Sixth-column restrictions for the SAME original C2 b-one source.
Both incoming modes and all original j,c,n bits remain. The four frame
utilities and terminal_reverse_five_one are exact attributed copies from
accepted source 2b3290b3666cc8465956eacbfddc98491baf2893, with zero new
credit. The downstream lower-bound argument is extracted from that same
accepted private proof; the b-one scalar emission and its original-root
intersection are new. No old inverse check or accepted proof is repeated.
This source has not entered native verification.
-/
namespace Actual196C2BOneSixthCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow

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

def BOneSixthRawCases (j n x : Nat) : Prop :=
  (n=0 ∧
    ((j=0 ∧ (x=7 ∨ x=8 ∨ x=9 ∨ x=16 ∨ x=17 ∨ x=18)) ∨
     (j=1 ∧ (x=8 ∨ x=9 ∨ x=17 ∨ x=18)))) ∨
  (n=1 ∧
    ((j=0 ∧ (x=7 ∨ x=8 ∨ x=16 ∨ x=17 ∨ x=18)) ∨
     (j=1 ∧ (x=8 ∨ x=17 ∨ x=18))))

def BOneUpperSixthCases (j n x : Nat) : Prop :=
  (n=0 ∧
    ((j=0 ∧ (x=7 ∨ x=8 ∨ x=9 ∨ x=18)) ∨ (j=1 ∧ x=9))) ∨
  (n=1 ∧ ((j=0 ∧ (x=7 ∨ x=8)) ∨ (j=1 ∧ x=8)))

def BOneSixthCases (j c n x : Nat) : Prop :=
  BOneSixthRawCases j n x ∧ (c=1 → BOneUpperSixthCases j n x)

private theorem terminal_sixth_lower
    (j z zt y yt beta b bt gamma Y B V U e g : Nat)
    (hj : j<2) (hzt : zt<2) (hyt : yt<2) (hbt : bt<2) (he : e<2)
    (hzc : SevenColumn.carry z zt=1)
    (hzy : y=SevenColumn.lowDigit z 1+SevenColumn.lowDigit z zt)
    (hyb : SevenColumn.carry y yt=beta)
    (hybval : b=SevenColumn.lowDigit y 0+SevenColumn.lowDigit y yt)
    (hbc : SevenColumn.carry b bt=gamma)
    (hY : Y=2*j)
    (hB : B=SevenColumn.lowDigit Y 0+SevenColumn.lowDigit Y beta)
    (hV : V=SevenColumn.lowDigit B 1+SevenColumn.lowDigit B gamma)
    (hU : U=SevenColumn.lowDigit V 0+SevenColumn.lowDigit 2 e)
    (hUg : SevenColumn.carry U g=0) : 9+2*j≤z := by
  have hz9 : 9≤z := by
    simp only [SevenColumn.carry] at hzc
    omega
  have hjcases : j=0 ∨ j=1 := by omega
  rcases hjcases with hj0 | hj1
  · omega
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
    omega

private theorem bone_sixth_scalar
    (j n x m t z : Nat)
    (hj : j<2) (hn : n<2) (hx : x≤18) (ht : t<2)
    (hxm : SevenColumn.carry x t=m)
    (hsz : z=SevenColumn.lowDigit x n+
      SevenColumn.lowDigit (2+j+9*n) m)
    (hz : 9+2*j≤z) : BOneSixthRawCases j n x := by
  have hjcases : j=0 ∨ j=1 := by omega
  have hncases : n=0 ∨ n=1 := by omega
  rcases hncases with hn0 | hn1
  · left
    refine ⟨hn0,?_⟩
    rcases hjcases with hj0 | hj1
    · left
      refine ⟨hj0,?_⟩
      simp only [hn0,hj0,SevenColumn.carry,SevenColumn.lowDigit] at hxm hsz hz
      omega
    · right
      refine ⟨hj1,?_⟩
      simp only [hn0,hj1,SevenColumn.carry,SevenColumn.lowDigit] at hxm hsz hz
      omega
  · right
    refine ⟨hn1,?_⟩
    rcases hjcases with hj0 | hj1
    · left
      refine ⟨hj0,?_⟩
      simp only [hn1,hj0,SevenColumn.carry,SevenColumn.lowDigit] at hxm hsz hz
      omega
    · right
      refine ⟨hj1,?_⟩
      simp only [hn1,hj1,SevenColumn.carry,SevenColumn.lowDigit] at hxm hsz hz
      omega

private theorem bone_sixth_root_intersection
    (j c n x : Nat) (w : Nat → Nat)
    (hp : wordPrefix w 6=[10,4,14,7+9*c,2+j+9*n,x])
    (hnot : wordPrefix w 6 ∉
      Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots)
    (hraw : BOneSixthRawCases j n x) : BOneSixthCases j c n x := by
  refine ⟨hraw,?_⟩
  intro hc1
  rcases hraw with ⟨hn0,hj⟩ | ⟨hn1,hj⟩
  · left
    refine ⟨hn0,?_⟩
    rcases hj with ⟨hj0,hx⟩ | ⟨hj1,hx⟩
    · left
      refine ⟨hj0,?_⟩
      have h16 : x≠16 := by
        intro hx16
        apply hnot
        rw [hp,hc1,hn0,hj0,hx16]
        decide
      have h17 : x≠17 := by
        intro hx17
        apply hnot
        rw [hp,hc1,hn0,hj0,hx17]
        decide
      omega
    · right
      refine ⟨hj1,?_⟩
      have h8 : x≠8 := by
        intro hx8
        apply hnot
        rw [hp,hc1,hn0,hj1,hx8]
        decide
      have h17 : x≠17 := by
        intro hx17
        apply hnot
        rw [hp,hc1,hn0,hj1,hx17]
        decide
      have h18 : x≠18 := by
        intro hx18
        apply hnot
        rw [hp,hc1,hn0,hj1,hx18]
        decide
      omega
  · right
    refine ⟨hn1,?_⟩
    rcases hj with ⟨hj0,hx⟩ | ⟨hj1,hx⟩
    · left
      refine ⟨hj0,?_⟩
      have h16 : x≠16 := by
        intro hx16
        apply hnot
        rw [hp,hc1,hn1,hj0,hx16]
        decide
      have h17 : x≠17 := by
        intro hx17
        apply hnot
        rw [hp,hc1,hn1,hj0,hx17]
        decide
      have h18 : x≠18 := by
        intro hx18
        apply hnot
        rw [hp,hc1,hn1,hj0,hx18]
        decide
      omega
    · right
      refine ⟨hj1,?_⟩
      have h17 : x≠17 := by
        intro hx17
        apply hnot
        rw [hp,hc1,hn1,hj1,hx17]
        decide
      have h18 : x≠18 := by
        intro hx18
        apply hnot
        rw [hp,hc1,hn1,hj1,hx18]
        decide
      omega

theorem bone_sixth_from_original_maps
    (K V J j c n : Nat) (hK : 9≤K) (hKV : K+1=V) (hVJ : V+1=J)
    (hj : j<2) (hn : n<2)
    (w z y b v u q : Nat → Nat)
    (hw : Admissible K w) (hz : Admissible V z)
    (hy : Admissible V y) (hb : Admissible V b)
    (hv : Admissible V v) (hu : Admissible J u) (hq : Admissible J q)
    (hwp : wordPrefix w 5=[10,4,14,7+9*c,2+j+9*n])
    (hzp : wordPrefix z 5=[1,5,9,12,9+j])
    (hyp : wordPrefix y 4=[2,11,9,5])
    (hbp : wordPrefix b 4=[5,2,9,11])
    (hvp : wordPrefix v 4=[10,5,9,2])
    (hup : wordPrefix u 4=[1,6,14,11])
    (hwc5 : DecimalDigits.carry w 5=n)
    (hzrev4 : DecimalDigits.carry z (V-4)=1)
    (hurev4 : DecimalDigits.carry u (J-4)=0)
    (hqrev4 : DecimalDigits.carry q (J-4)=0)
    (hwg : DecimalDigits.carry w K=1)
    (hzn : DecimalDigits.carry z V=0)
    (hyn : DecimalDigits.carry y V=0)
    (hbn : DecimalDigits.carry b V=0)
    (hvg : DecimalDigits.carry v V=1)
    (hun : DecimalDigits.carry u J=0)
    (hwz : ∀ i, i<V → nextColumns w K i=z i)
    (hzy : ∀ i, i<V → nextColumns z V i=y i)
    (hyb : ∀ i, i<V → nextColumns y V i=b i)
    (hbv : ∀ i, i<V → nextColumns b V i=v i)
    (hvu : ∀ i, i<J → nextColumns v V i=u i)
    (huq : ∀ i, i<J → nextColumns u J i=q i)
    (hune : u 4≠9)
    (hnot : wordPrefix w 6 ∉
      Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots) :
    BOneSixthCases j c n (w 5) ∧
      DecimalDigits.carry z (V-5)=1 ∧ 9+2*j≤z 5 := by
  have hzp4 : wordPrefix z 4=[1,5,9,12] := by
    have h := congrArg (fun p : List Nat => p.take 4) hzp
    change wordPrefix z 4=[1,5,9,12] at h
    exact h
  have hz4 := congrArg (fun p : List Nat => p.getD 4 0) hzp
  change z 4=9+j at hz4
  have hw4 := congrArg (fun p : List Nat => p.getD 4 0) hwp
  change w 4=2+j+9*n at hw4
  obtain ⟨_hz2,_hz3,_hzc3,hzc4⟩ := prefix_four_frame z 1 5 9 12 hzp4
  obtain ⟨_hy2,_hy3,_hyc3,hyc4⟩ := prefix_four_frame y 2 11 9 5 hyp
  obtain ⟨_hb2,_hb3,_hbc3,hbc4⟩ := prefix_four_frame b 5 2 9 11 hbp
  obtain ⟨_hv2,hv3,_hvc3,hvc4⟩ := prefix_four_frame v 10 5 9 2 hvp
  obtain ⟨_hu2,_hu3,_huc3,huc4⟩ := prefix_four_frame u 1 6 14 11 hup
  change DecimalDigits.carry z 4=1 at hzc4
  change DecimalDigits.carry y 4=0 at hyc4
  change DecimalDigits.carry b 4=1 at hbc4
  change DecimalDigits.carry v 4=0 at hvc4
  change DecimalDigits.carry u 4=1 at huc4
  have hwr6 := DecimalDigits.carry_bounded w K hw.2.2.1 (K-6) (by omega)
  have hzr5 := DecimalDigits.carry_bounded z V hz.2.2.1 (V-5) (by omega)
  have hzr6 := DecimalDigits.carry_bounded z V hz.2.2.1 (V-6) (by omega)
  have hyr5 := DecimalDigits.carry_bounded y V hy.2.2.1 (V-5) (by omega)
  have hyr6 := DecimalDigits.carry_bounded y V hy.2.2.1 (V-6) (by omega)
  have hbr5 := DecimalDigits.carry_bounded b V hb.2.2.1 (V-5) (by omega)
  have hbr6 := DecimalDigits.carry_bounded b V hb.2.2.1 (V-6) (by omega)
  have hvr4 := DecimalDigits.carry_bounded v V hv.2.2.1 (V-4) (by omega)
  have hvr5 := DecimalDigits.carry_bounded v V hv.2.2.1 (V-5) (by omega)
  have hur5 := DecimalDigits.carry_bounded u J hu.2.2.1 (J-5) (by omega)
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
  have hzlower := terminal_sixth_lower
    j (z 5) (DecimalDigits.carry z (V-6)) (y 5) (DecimalDigits.carry y (V-6))
    (DecimalDigits.carry y (V-5)) (b 5) (DecimalDigits.carry b (V-6))
    (DecimalDigits.carry b (V-5)) (y 4) (b 4) (v 4) (u 4)
    (DecimalDigits.carry v (V-4)) (DecimalDigits.carry u (J-5))
    hj (by omega) (by omega) (by omega) (by omega)
    hzt5 hzo5 hyt5 hyo5 hbt5 hy4 hyo4 hbo4 hvo4 hut4
  have hraw := bone_sixth_scalar
    j n (w 5) (DecimalDigits.carry w (K-5))
    (DecimalDigits.carry w (K-6)) (z 5)
    hj hn (hw.2.2.1 5 (by omega)) (by omega) hwt5 hwo5 hzlower
  have hprefix : wordPrefix w 6=[10,4,14,7+9*c,2+j+9*n,w 5] := by
    have h := congrArg (fun p : List Nat => p++[w 5]) hwp
    change wordPrefix w 6=[10,4,14,7+9*c,2+j+9*n,w 5] at h
    exact h
  exact ⟨bone_sixth_root_intersection j c n (w 5) w hprefix hnot hraw,
    hzrev5,hzlower⟩

#print axioms bone_sixth_from_original_maps

end Actual196C2BOneSixthCoupling
