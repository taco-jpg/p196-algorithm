import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2GrowingExclusion

/-!
Original C2 nongrowing fifth attachment.
The SAME original actual rows and all complete maps are retained. The original
LowGrowthWord excludes the intermediate fifth 9; the three preceding NG maps
then force the earlier [1,5,9,12] row to have fifth 9 or 10.

The four local folded-frame utilities and the late whole-word proof pattern
are attributed to source 480b1d92da18ebd9e158c4260b45351e3f3c79ce.
Their reused content has zero new credit. No additional original time,
width, entrance or occurrence premise is introduced.
-/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2NongrowingFifths

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow Agent124.FastPred
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196OneGrowthFirstHitPreimage Actual196OneGrowthFirstHitGrowingWindows
open Actual196OneGrowthFirstHitSeventeenRestriction
open Actual196OneGrowthFirstHitSeventeenBoundary
open Actual196OneGrowthFirstHitSeventeenLowFourths
open Actual196OneGrowthFirstHitSeventeenWordCoupling
open Actual196OneGrowthFirstHitSeventeenLowTerminalTwo
open Actual196FourteenSourceEighteenZeroReturn
open Actual196OneGrowthFirstHitSeventeenOriginalC2GrowingExclusion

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



private theorem original_u_fifth_nine_false
    (V J L s : Nat) (hV : 6 ≤ V)
    (hVJ : V+1=J) (hJL : J+1=L) (hsbit : s<2)
    (v u q r h a f e p : Nat → Nat)
    (hv : Admissible V v) (hu : Admissible J u)
    (hq : Admissible J q) (hr : Admissible J r) (hh : Admissible J h)
    (ha : Admissible L a) (hf : Admissible L f)
    (he : Admissible L e) (hp : Admissible L p)
    (hvp : wordPrefix v 4=[10,5,9,2])
    (hup : wordPrefix u 4=[1,6,14,11])
    (hqp : wordPrefix q 4=[2,13,9,q 3]) (hqsmall : q 3≤3)
    (hrp : wordPrefix r 4=[5,6,9,r 3]) (hrsmall : r 3≤7)
    (hhp : wordPrefix h 4=[10,12,18,h 3])
    (hap : a 0=1 ∧ a 1=4 ∧ a 2=12)
    (hfp : f 0=2 ∧ f 1=9 ∧ f 2=5)
    (hep : e 0=4 ∧ e 1=18 ∧ e 2=10+s)
    (hpp : p 0=9 ∧ p 1=17 ∧ p 2=2+s)
    (hvg : DecimalDigits.carry v V=1)
    (hun : DecimalDigits.carry u J=0)
    (hqn : DecimalDigits.carry q J=0)
    (hrn : DecimalDigits.carry r J=0)
    (hhg : DecimalDigits.carry h J=1)
    (han : DecimalDigits.carry a L=0)
    (hfn : DecimalDigits.carry f L=0)
    (hen : DecimalDigits.carry e L=0)
    (hpg : DecimalDigits.carry p L=1)
    (hvu : ∀ i, i<J → nextColumns v V i=u i)
    (huq : ∀ i, i<J → nextColumns u J i=q i)
    (hqr : ∀ i, i<J → nextColumns q J i=r i)
    (hrh : ∀ i, i<J → nextColumns r J i=h i)
    (hha : ∀ i, i<L → nextColumns h J i=a i)
    (haf : ∀ i, i<L → nextColumns a L i=f i)
    (hfe : ∀ i, i<L → nextColumns f L i=e i)
    (hepmap : ∀ i, i<L → nextColumns e L i=p i)
    (hufour : u 4=9)
    (hword : LowGrowthWord (nextColumns p L) (L+1)) : False := by
  obtain ⟨_hv2,hv3,_hvc3,hvc4⟩ := prefix_four_frame v 10 5 9 2 hvp
  obtain ⟨_hu2,hu3,huc3,huc4⟩ := prefix_four_frame u 1 6 14 11 hup
  obtain ⟨_hq2,_hq3,hqc3,hqc4⟩ := prefix_four_frame q 2 13 9 (q 3) hqp
  obtain ⟨_hr2,_hr3,hrc3,hrc4⟩ := prefix_four_frame r 5 6 9 (r 3) hrp
  obtain ⟨hh2,_hh3,hhc3,hhc4⟩ := prefix_four_frame h 10 12 18 (h 3) hhp
  change DecimalDigits.carry v 4=0 at hvc4
  change DecimalDigits.carry u 3=1 at huc3
  change DecimalDigits.carry u 4=1 at huc4
  change DecimalDigits.carry q 3=1 at hqc3
  change DecimalDigits.carry r 3=0 at hrc3
  change DecimalDigits.carry h 3=1 at hhc3
  have hvr4 := DecimalDigits.carry_bounded v V hv.2.2.1 (V-4) (by omega)
  have hvr5 := DecimalDigits.carry_bounded v V hv.2.2.1 (V-5) (by omega)
  have hvt4 := reverse_frame v V 4 hv (by omega)
  change SevenColumn.carry (v 4) (DecimalDigits.carry v (V-5)) =
    DecimalDigits.carry v (V-4) at hvt4
  have hur4 := DecimalDigits.carry_bounded u J hu.2.2.1 (J-4) (by omega)
  have hur5 := DecimalDigits.carry_bounded u J hu.2.2.1 (J-5) (by omega)
  have hur6 := DecimalDigits.carry_bounded u J hu.2.2.1 (J-6) (by omega)
  have hut4 := reverse_frame u J 4 hu (by omega)
  change SevenColumn.carry (u 4) (DecimalDigits.carry u (J-5)) =
    DecimalDigits.carry u (J-4) at hut4
  have hut5 := reverse_frame u J 5 hu (by omega)
  change SevenColumn.carry (u 5) (DecimalDigits.carry u (J-6)) =
    DecimalDigits.carry u (J-5) at hut5
  have hqr4 := DecimalDigits.carry_bounded q J hq.2.2.1 (J-4) (by omega)
  have hqr5 := DecimalDigits.carry_bounded q J hq.2.2.1 (J-5) (by omega)
  have hqr6 := DecimalDigits.carry_bounded q J hq.2.2.1 (J-6) (by omega)
  have hqt4 := reverse_frame q J 4 hq (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (J-5)) =
    DecimalDigits.carry q (J-4) at hqt4
  have hqt5 := reverse_frame q J 5 hq (by omega)
  change SevenColumn.carry (q 5) (DecimalDigits.carry q (J-6)) =
    DecimalDigits.carry q (J-5) at hqt5
  have hrr4 := DecimalDigits.carry_bounded r J hr.2.2.1 (J-4) (by omega)
  have hrr5 := DecimalDigits.carry_bounded r J hr.2.2.1 (J-5) (by omega)
  have hrr6 := DecimalDigits.carry_bounded r J hr.2.2.1 (J-6) (by omega)
  have hrt4 := reverse_frame r J 4 hr (by omega)
  change SevenColumn.carry (r 4) (DecimalDigits.carry r (J-5)) =
    DecimalDigits.carry r (J-4) at hrt4
  have hrt5 := reverse_frame r J 5 hr (by omega)
  change SevenColumn.carry (r 5) (DecimalDigits.carry r (J-6)) =
    DecimalDigits.carry r (J-5) at hrt5
  have hhr3 := DecimalDigits.carry_bounded h J hh.2.2.1 (J-3) (by omega)
  have hhr4 := DecimalDigits.carry_bounded h J hh.2.2.1 (J-4) (by omega)
  have hhr5 := DecimalDigits.carry_bounded h J hh.2.2.1 (J-5) (by omega)
  have hhr6 := DecimalDigits.carry_bounded h J hh.2.2.1 (J-6) (by omega)
  have hht3 := reverse_frame h J 3 hh (by omega)
  change SevenColumn.carry (h 3) (DecimalDigits.carry h (J-4)) =
    DecimalDigits.carry h (J-3) at hht3
  have hht4 := reverse_frame h J 4 hh (by omega)
  change SevenColumn.carry (h 4) (DecimalDigits.carry h (J-5)) =
    DecimalDigits.carry h (J-4) at hht4
  have hht5 := reverse_frame h J 5 hh (by omega)
  change SevenColumn.carry (h 5) (DecimalDigits.carry h (J-6)) =
    DecimalDigits.carry h (J-5) at hht5
  have har4 := DecimalDigits.carry_bounded a L ha.2.2.1 (L-4) (by omega)
  have har5 := DecimalDigits.carry_bounded a L ha.2.2.1 (L-5) (by omega)
  have har6 := DecimalDigits.carry_bounded a L ha.2.2.1 (L-6) (by omega)
  have hat4 := reverse_frame a L 4 ha (by omega)
  change SevenColumn.carry (a 4) (DecimalDigits.carry a (L-5)) =
    DecimalDigits.carry a (L-4) at hat4
  have hat5 := reverse_frame a L 5 ha (by omega)
  change SevenColumn.carry (a 5) (DecimalDigits.carry a (L-6)) =
    DecimalDigits.carry a (L-5) at hat5
  have hfr4 := DecimalDigits.carry_bounded f L hf.2.2.1 (L-4) (by omega)
  have hfr5 := DecimalDigits.carry_bounded f L hf.2.2.1 (L-5) (by omega)
  have hfr6 := DecimalDigits.carry_bounded f L hf.2.2.1 (L-6) (by omega)
  have hft4 := reverse_frame f L 4 hf (by omega)
  change SevenColumn.carry (f 4) (DecimalDigits.carry f (L-5)) =
    DecimalDigits.carry f (L-4) at hft4
  have hft5 := reverse_frame f L 5 hf (by omega)
  change SevenColumn.carry (f 5) (DecimalDigits.carry f (L-6)) =
    DecimalDigits.carry f (L-5) at hft5
  have her4 := DecimalDigits.carry_bounded e L he.2.2.1 (L-4) (by omega)
  have her5 := DecimalDigits.carry_bounded e L he.2.2.1 (L-5) (by omega)
  have het4 := reverse_frame e L 4 he (by omega)
  change SevenColumn.carry (e 4) (DecimalDigits.carry e (L-5)) =
    DecimalDigits.carry e (L-4) at het4
  have hvo4 := growing_emission v V 4 hv (by omega) (by decide) hvg
  change nextColumns v V 4 =
    SevenColumn.lowDigit (v 4) (DecimalDigits.carry v 4) +
    SevenColumn.lowDigit (v 3) (DecimalDigits.carry v (V-4)) at hvo4
  rw [hvu 4 (by omega)] at hvo4
  have hvo5 := growing_emission v V 5 hv (by omega) (by decide) hvg
  change nextColumns v V 5 =
    SevenColumn.lowDigit (v 5) (DecimalDigits.carry v 5) +
    SevenColumn.lowDigit (v 4) (DecimalDigits.carry v (V-5)) at hvo5
  rw [hvu 5 (by omega)] at hvo5
  have huo3 := nongrowing_emission u J 3 hu (by omega) hun
  change nextColumns u J 3 =
    SevenColumn.lowDigit (u 3) (DecimalDigits.carry u 3) +
    SevenColumn.lowDigit (u 3) (DecimalDigits.carry u (J-4)) at huo3
  rw [huq 3 (by omega)] at huo3
  have huo4 := nongrowing_emission u J 4 hu (by omega) hun
  change nextColumns u J 4 =
    SevenColumn.lowDigit (u 4) (DecimalDigits.carry u 4) +
    SevenColumn.lowDigit (u 4) (DecimalDigits.carry u (J-5)) at huo4
  rw [huq 4 (by omega)] at huo4
  have huo5 := nongrowing_emission u J 5 hu (by omega) hun
  change nextColumns u J 5 =
    SevenColumn.lowDigit (u 5) (DecimalDigits.carry u 5) +
    SevenColumn.lowDigit (u 5) (DecimalDigits.carry u (J-6)) at huo5
  rw [huq 5 (by omega)] at huo5
  have hqo3 := nongrowing_emission q J 3 hq (by omega) hqn
  change nextColumns q J 3 =
    SevenColumn.lowDigit (q 3) (DecimalDigits.carry q 3) +
    SevenColumn.lowDigit (q 3) (DecimalDigits.carry q (J-4)) at hqo3
  rw [hqr 3 (by omega)] at hqo3
  have hqo4 := nongrowing_emission q J 4 hq (by omega) hqn
  change nextColumns q J 4 =
    SevenColumn.lowDigit (q 4) (DecimalDigits.carry q 4) +
    SevenColumn.lowDigit (q 4) (DecimalDigits.carry q (J-5)) at hqo4
  rw [hqr 4 (by omega)] at hqo4
  have hqo5 := nongrowing_emission q J 5 hq (by omega) hqn
  change nextColumns q J 5 =
    SevenColumn.lowDigit (q 5) (DecimalDigits.carry q 5) +
    SevenColumn.lowDigit (q 5) (DecimalDigits.carry q (J-6)) at hqo5
  rw [hqr 5 (by omega)] at hqo5
  have hro3 := nongrowing_emission r J 3 hr (by omega) hrn
  change nextColumns r J 3 =
    SevenColumn.lowDigit (r 3) (DecimalDigits.carry r 3) +
    SevenColumn.lowDigit (r 3) (DecimalDigits.carry r (J-4)) at hro3
  rw [hrh 3 (by omega)] at hro3
  have hro4 := nongrowing_emission r J 4 hr (by omega) hrn
  change nextColumns r J 4 =
    SevenColumn.lowDigit (r 4) (DecimalDigits.carry r 4) +
    SevenColumn.lowDigit (r 4) (DecimalDigits.carry r (J-5)) at hro4
  rw [hrh 4 (by omega)] at hro4
  have hro5 := nongrowing_emission r J 5 hr (by omega) hrn
  change nextColumns r J 5 =
    SevenColumn.lowDigit (r 5) (DecimalDigits.carry r 5) +
    SevenColumn.lowDigit (r 5) (DecimalDigits.carry r (J-6)) at hro5
  rw [hrh 5 (by omega)] at hro5
  have hho3 := growing_emission h J 3 hh (by omega) (by decide) hhg
  change nextColumns h J 3 =
    SevenColumn.lowDigit (h 3) (DecimalDigits.carry h 3) +
    SevenColumn.lowDigit (h 2) (DecimalDigits.carry h (J-3)) at hho3
  rw [hha 3 (by omega)] at hho3
  have hho4 := growing_emission h J 4 hh (by omega) (by decide) hhg
  change nextColumns h J 4 =
    SevenColumn.lowDigit (h 4) (DecimalDigits.carry h 4) +
    SevenColumn.lowDigit (h 3) (DecimalDigits.carry h (J-4)) at hho4
  rw [hha 4 (by omega)] at hho4
  have hho5 := growing_emission h J 5 hh (by omega) (by decide) hhg
  change nextColumns h J 5 =
    SevenColumn.lowDigit (h 5) (DecimalDigits.carry h 5) +
    SevenColumn.lowDigit (h 4) (DecimalDigits.carry h (J-5)) at hho5
  rw [hha 5 (by omega)] at hho5
  have hao3 := nongrowing_emission a L 3 ha (by omega) han
  change nextColumns a L 3 =
    SevenColumn.lowDigit (a 3) (DecimalDigits.carry a 3) +
    SevenColumn.lowDigit (a 3) (DecimalDigits.carry a (L-4)) at hao3
  rw [haf 3 (by omega)] at hao3
  have hao4 := nongrowing_emission a L 4 ha (by omega) han
  change nextColumns a L 4 =
    SevenColumn.lowDigit (a 4) (DecimalDigits.carry a 4) +
    SevenColumn.lowDigit (a 4) (DecimalDigits.carry a (L-5)) at hao4
  rw [haf 4 (by omega)] at hao4
  have hao5 := nongrowing_emission a L 5 ha (by omega) han
  change nextColumns a L 5 =
    SevenColumn.lowDigit (a 5) (DecimalDigits.carry a 5) +
    SevenColumn.lowDigit (a 5) (DecimalDigits.carry a (L-6)) at hao5
  rw [haf 5 (by omega)] at hao5
  have hfo3 := nongrowing_emission f L 3 hf (by omega) hfn
  change nextColumns f L 3 =
    SevenColumn.lowDigit (f 3) (DecimalDigits.carry f 3) +
    SevenColumn.lowDigit (f 3) (DecimalDigits.carry f (L-4)) at hfo3
  rw [hfe 3 (by omega)] at hfo3
  have hfo4 := nongrowing_emission f L 4 hf (by omega) hfn
  change nextColumns f L 4 =
    SevenColumn.lowDigit (f 4) (DecimalDigits.carry f 4) +
    SevenColumn.lowDigit (f 4) (DecimalDigits.carry f (L-5)) at hfo4
  rw [hfe 4 (by omega)] at hfo4
  have heo3 := nongrowing_emission e L 3 he (by omega) hen
  change nextColumns e L 3 =
    SevenColumn.lowDigit (e 3) (DecimalDigits.carry e 3) +
    SevenColumn.lowDigit (e 3) (DecimalDigits.carry e (L-4)) at heo3
  rw [hepmap 3 (by omega)] at heo3
  have heo4 := nongrowing_emission e L 4 he (by omega) hen
  change nextColumns e L 4 =
    SevenColumn.lowDigit (e 4) (DecimalDigits.carry e 4) +
    SevenColumn.lowDigit (e 4) (DecimalDigits.carry e (L-5)) at heo4
  rw [hepmap 4 (by omega)] at heo4

  rw [hu3,huc3] at huo3
  have hqthree : q 3=3 := by
    simp only [SevenColumn.lowDigit] at huo3
    omega
  have hurev4 : DecimalDigits.carry u (J-4)=0 := by
    simp only [SevenColumn.lowDigit] at huo3
    omega
  rw [hqthree,hqc3] at hqo3
  have hrthree : r 3=7 := by
    simp only [SevenColumn.lowDigit] at hqo3
    omega
  have hqrev4 : DecimalDigits.carry q (J-4)=0 := by
    simp only [SevenColumn.lowDigit] at hqo3
    omega
  rw [hqthree] at hqc4
  change DecimalDigits.carry q 4=0 at hqc4
  rw [hrthree] at hrc4
  change DecimalDigits.carry r 4=0 at hrc4
  rw [hurev4] at hut4
  rw [hqrev4] at hqt4
  have hvfour_bound := hv.2.2.1 4 (by omega)
  have hvfour_cases : v 4=7 ∨ v 4=16 := by
    rw [hvc4,hv3,hufour] at hvo4
    have hreverse : DecimalDigits.carry v (V-4)=0 ∨
        DecimalDigits.carry v (V-4)=1 := by omega
    rcases hreverse with hzero | hone
    · rw [hzero] at hvo4 hvt4
      left
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hvo4 hvt4
      omega
    · rw [hone] at hvo4 hvt4
      right
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hvo4 hvt4
      omega
  have hurev5 : DecimalDigits.carry u (J-5)=0 := by
    rw [hufour] at hut4
    simp only [SevenColumn.carry] at hut4
    omega
  rw [hufour,hurev5,huc4] at huo4
  have hqfour : q 4=9 := by simpa only [SevenColumn.lowDigit] using huo4
  have hqrev5 : DecimalDigits.carry q (J-5)=0 := by
    rw [hqfour] at hqt4
    simp only [SevenColumn.carry] at hqt4
    omega
  rw [hqfour,hqc4,hqrev5] at hqo4
  have hrfour : r 4=18 := by simpa only [SevenColumn.lowDigit] using hqo4
  have hrrev4 : DecimalDigits.carry r (J-4)=1 := by
    rw [hrfour] at hrt4
    simp only [SevenColumn.carry] at hrt4
    omega
  rw [hrthree,hrc3,hrrev4] at hro3
  have hhthree : h 3=15 := by simpa only [SevenColumn.lowDigit] using hro3
  rw [hhthree] at hhc4
  change DecimalDigits.carry h 4=1 at hhc4


  have huc5 : DecimalDigits.carry u 5=1 := by
    change (u 4+DecimalDigits.carry u 4)/10=1
    rw [hufour,huc4]
  have hqc5 : DecimalDigits.carry q 5=0 := by
    change (q 4+DecimalDigits.carry q 4)/10=0
    rw [hqfour,hqc4]
  have hrc5 : DecimalDigits.carry r 5=1 := by
    change (r 4+DecimalDigits.carry r 4)/10=1
    rw [hrfour,hrc4]
  have husix_lower : 6≤u 5 := by
    have hlow : 6≤SevenColumn.lowDigit (v 4) (DecimalDigits.carry v (V-5)) := by
      rcases hvfour_cases with h7 | h16
      · rw [h7]
        simp only [SevenColumn.lowDigit]
        omega
      · rw [h16]
        simp only [SevenColumn.lowDigit]
        omega
    omega
  rw [hurev5] at hut5
  rw [hqrev5] at hqt5
  have husix_upper : u 5≤9 := by
    simp only [SevenColumn.carry] at hut5
    omega
  have hqsix_upper : q 5≤9 := by
    simp only [SevenColumn.carry] at hqt5
    omega
  rw [huc5] at huo5
  have husix : u 5=9 := by
    by_cases h9 : u 5=9
    · exact h9
    · have h8 : u 5≤8 := by omega
      simp only [SevenColumn.lowDigit] at huo5
      omega
  have hurev6 : DecimalDigits.carry u (J-6)=0 := by
    rw [husix] at hut5
    simp only [SevenColumn.carry] at hut5
    omega
  rw [husix,hurev6] at huo5
  have hqsix : q 5=9 := by simpa only [SevenColumn.lowDigit] using huo5
  have hqrev6 : DecimalDigits.carry q (J-6)=0 := by
    rw [hqsix] at hqt5
    simp only [SevenColumn.carry] at hqt5
    omega
  rw [hqsix,hqc5,hqrev6] at hqo5
  have hrsix : r 5=18 := by simpa only [SevenColumn.lowDigit] using hqo5
  have hrrev5 : DecimalDigits.carry r (J-5)=1 := by
    rw [hrsix] at hrt5
    simp only [SevenColumn.carry] at hrt5
    omega
  rw [hrfour,hrc4,hrrev5] at hro4
  have hhfour : h 4=17 := by simpa only [SevenColumn.lowDigit] using hro4
  rw [hrsix,hrc5] at hro5
  have hhsix : h 5=17 ∨ h 5=18 := by
    simp only [SevenColumn.lowDigit] at hro5
    omega
  have hhrev3 : DecimalDigits.carry h (J-3)=1 := by
    rw [hhthree] at hht3
    simp only [SevenColumn.carry] at hht3
    omega
  have hhrev4 : DecimalDigits.carry h (J-4)=1 := by
    rw [hhfour] at hht4
    simp only [SevenColumn.carry] at hht4
    omega
  have hhrev5 : DecimalDigits.carry h (J-5)=1 := by
    simp only [SevenColumn.carry] at hht5
    omega
  have hhc5 : DecimalDigits.carry h 5=1 := by
    change (h 4+DecimalDigits.carry h 4)/10=1
    rw [hhfour,hhc4]
  rw [hhthree,hh2,hhc3,hhrev3] at hho3
  have hathree : a 3=15 := by simpa only [SevenColumn.lowDigit] using hho3
  rw [hhfour,hhc4,hhthree,hhrev4] at hho4
  have hafour : a 4=14 := by simpa only [SevenColumn.lowDigit] using hho4
  rw [hhc5,hhfour,hhrev5] at hho5
  have hasix : a 5=16 ∨ a 5=17 := by
    rcases hhsix with h17 | h18
    · rw [h17] at hho5
      left
      simpa only [SevenColumn.lowDigit] using hho5
    · rw [h18] at hho5
      right
      simpa only [SevenColumn.lowDigit] using hho5

  have hac3 : DecimalDigits.carry a 3=1 := by
    change (a 2+(a 1+(a 0+0)/10)/10)/10=1
    rw [hap.1,hap.2.1,hap.2.2]
  have hac4 : DecimalDigits.carry a 4=1 := by
    change (a 3+DecimalDigits.carry a 3)/10=1
    rw [hathree,hac3]
  have hac5 : DecimalDigits.carry a 5=1 := by
    change (a 4+DecimalDigits.carry a 4)/10=1
    rw [hafour,hac4]
  have harev4 : DecimalDigits.carry a (L-4)=1 := by
    rw [hafour] at hat4
    simp only [SevenColumn.carry] at hat4
    omega
  have harev5 : DecimalDigits.carry a (L-5)=1 := by
    simp only [SevenColumn.carry] at hat5
    omega
  rw [hathree,hac3,harev4] at hao3
  have hfthree : f 3=12 := by simpa only [SevenColumn.lowDigit] using hao3
  rw [hafour,hac4,harev5] at hao4
  have hffour : f 4=10 := by simpa only [SevenColumn.lowDigit] using hao4
  rw [hac5] at hao5
  have hfsix_lower : 13≤f 5 := by
    rcases hasix with h16 | h17
    · rw [h16] at hao5
      simp only [SevenColumn.lowDigit] at hao5
      omega
    · rw [h17] at hao5
      simp only [SevenColumn.lowDigit] at hao5
      omega
  have hfsix_upper : f 5≤16 := by
    rcases hasix with h16 | h17
    · rw [h16] at hao5
      simp only [SevenColumn.lowDigit] at hao5
      omega
    · rw [h17] at hao5
      simp only [SevenColumn.lowDigit] at hao5
      omega
  have hfc3 : DecimalDigits.carry f 3=0 := by
    change (f 2+(f 1+(f 0+0)/10)/10)/10=0
    rw [hfp.1,hfp.2.1,hfp.2.2]
  have hfc4 : DecimalDigits.carry f 4=1 := by
    change (f 3+DecimalDigits.carry f 3)/10=1
    rw [hfthree,hfc3]
  have hfrev4 : DecimalDigits.carry f (L-4)=1 := by
    rw [hffour] at hft4
    simp only [SevenColumn.carry] at hft4
    omega
  have hfrev5 : DecimalDigits.carry f (L-5)=1 := by
    simp only [SevenColumn.carry] at hft5
    omega
  rw [hfthree,hfc3,hfrev4] at hfo3
  have hethree : e 3=5 := by simpa only [SevenColumn.lowDigit] using hfo3
  rw [hffour,hfc4,hfrev5] at hfo4
  have hefour : e 4=2 := by simpa only [SevenColumn.lowDigit] using hfo4
  have hec3 : DecimalDigits.carry e 3=1 := by
    change (e 2+(e 1+(e 0+0)/10)/10)/10=1
    rw [hep.1,hep.2.1,hep.2.2]
    omega
  have hec4 : DecimalDigits.carry e 4=0 := by
    change (e 3+DecimalDigits.carry e 3)/10=0
    rw [hethree,hec3]
  have herev4 : DecimalDigits.carry e (L-4)=0 := by
    rw [hefour] at het4
    simp only [SevenColumn.carry] at het4
    omega
  rw [hethree,hec3,herev4] at heo3
  have hpthree : p 3=11 := by simpa only [SevenColumn.lowDigit] using heo3
  rw [hefour,hec4] at heo4
  have hpfour : p 4=4 ∨ p 4=5 := by
    simp only [SevenColumn.lowDigit] at heo4
    omega

  have hwindow := growing_ordinary_window_constraint p L 2 hp hpg hword
    (by omega) (by rw [hpp.2.2]; omega)
    (by change p 3≠9; omega)
    (by change p 4≠9; omega)
  have hleft : adjacentWeight p 2=4+s := by
    change digitWeight (p 2)+digitWeight (p 3)=4+s
    rw [hpp.2.2,hpthree]
    simp only [digitWeight]
    omega
  have hright : adjacentWeight p (2+1)=6 ∨ adjacentWeight p (2+1)=7 := by
    change digitWeight (p 3)+digitWeight (p 4)=6 ∨
      digitWeight (p 3)+digitWeight (p 4)=7
    rw [hpthree]
    rcases hpfour with h4 | h5
    · rw [h4]; left; rfl
    · rw [h5]; right; rfl
  have hbound := hwindow.1 (by rw [hleft]; omega) (by omega)
  rw [hleft] at hbound
  rcases hright with h6 | h7
  · rw [h6] at hbound
    simp only [digitWeight] at hbound
    omega
  · rw [h7] at hbound
    simp only [digitWeight] at hbound
    omega




theorem original_c2_u_fifth_not_nine
    (t L s J V : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalLowC2Attachment t L s J V p e f a h r q u v)
    (hpg : DecimalDigits.carry (columnSum p L) L=1)
    (hword : LowGrowthWord (nextColumns (columnSum p L) L) (L+1)) :
    columnSum u J 4 ≠ 9 := by
  have hv : Admissible V (columnSum v V) :=
    canonical_admissible _ _ _ history.fourth
  have hv1 := congrArg (fun w : List Nat => w.getD 1 0) history.fourth_prefix
  have hv3 := congrArg (fun w : List Nat => w.getD 3 0) history.fourth_prefix
  change columnSum v V 1=5 at hv1
  change columnSum v V 3=2 at hv3
  have hV6 : 6≤V := by
    have hV5 := history.fourth_source_width
    by_cases h5 : V=5
    · have hs := hv.2.2.2.1 1 (by omega)
      have hi : V-1-1=3 := by omega
      rw [hi,hv1,hv3] at hs
      omega
    · omega
  intro hufour
  exact original_u_fifth_nine_false V J L s hV6
    history.fourth_step history.boundary.width_step history.previous.bit
    (columnSum v V) (columnSum u J) (columnSum q J)
    (columnSum r J) (columnSum h J) (columnSum a L) (columnSum f L)
    (columnSum e L) (columnSum p L)
    hv
    (canonical_admissible _ _ _ history.third)
    (canonical_admissible _ _ _ history.second)
    (canonical_admissible _ _ _ history.first)
    (canonical_admissible _ _ _ history.boundary.earlier)
    (canonical_admissible _ _ _ history.previous.third)
    (canonical_admissible _ _ _ history.previous.second)
    (canonical_admissible _ _ _ history.previous.first)
    (canonical_admissible _ _ _ history.previous.current)
    history.fourth_prefix history.third_prefix
    history.second_prefix history.second_small
    history.first_prefix history.first_small history.current_large
    history.previous.third_prefix history.previous.second_prefix
    history.previous.first_prefix history.previous.current_prefix
    history.fourth_mode history.third_mode history.second_mode
    history.first_mode history.boundary.mode history.previous.third_mode
    history.previous.second_mode history.previous.first_mode hpg
    history.fourth_columns history.third_columns history.second_columns
    history.first_columns history.boundary.columns history.previous.third_columns
    history.previous.second_columns history.previous.first_columns hufour hword



private theorem preceding_fifth_scalar
    (z y b v u q zp yp bp vp up qp vu : Nat)
    (hz : z≤18) (hy : y≤18) (hb : b≤18)
    (hv : v≤18) (hu : u≤18) (hq : q≤18)
    (hzp : zp<2) (hyp : yp<2) (hbp : bp<2)
    (hvp : vp<2) (hup : up<2) (hqp : qp<2) (hvu : vu<2)
    (hzc : SevenColumn.carry z zp=1)
    (hyc : SevenColumn.carry y yp=0)
    (hbc : SevenColumn.carry b bp=0)
    (hvc : SevenColumn.carry v vp=vu)
    (huc : SevenColumn.carry u up=0)
    (hqc : SevenColumn.carry q qp=0)
    (hzy : y=SevenColumn.lowDigit z 1+SevenColumn.lowDigit z zp)
    (hyb : b=SevenColumn.lowDigit y 0+SevenColumn.lowDigit y yp)
    (hbv : v=SevenColumn.lowDigit b 1+SevenColumn.lowDigit b bp)
    (hvuq : u=SevenColumn.lowDigit v 0+SevenColumn.lowDigit 2 vu)
    (huq : q=SevenColumn.lowDigit u 1+SevenColumn.lowDigit u up)
    (hune : u≠9) : z=9 ∨ z=10 := by
  have hz9 : 9≤z := by
    simp only [SevenColumn.carry] at hzc
    omega
  have hy9 : y≤9 := by
    simp only [SevenColumn.carry] at hyc
    omega
  have hb9 : b≤9 := by
    simp only [SevenColumn.carry] at hbc
    omega
  have hu8 : u≤8 := by
    simp only [SevenColumn.carry] at huc
    omega
  have hq9 : q≤9 := by
    simp only [SevenColumn.carry] at hqc
    omega
  have hu4 : u≤4 := by
    simp only [SevenColumn.lowDigit] at huq
    omega
  have hbne : b≠9 := by
    intro h9
    have hp0 : bp=0 := by
      simp only [SevenColumn.carry,h9] at hbc
      omega
    have hv9 : v=9 := by
      simpa only [SevenColumn.lowDigit,h9,hp0] using hbv
    rw [hv9] at hvuq
    simp only [SevenColumn.lowDigit] at hvuq
    omega
  have hb8 : b≤8 := by omega
  have hvpos : 1≤v := by
    simp only [SevenColumn.lowDigit] at hbv
    omega
  have hvcases : v=1 ∨ v=2 ∨ v=10 ∨ v=11 := by
    by_cases hlow : v<10
    · simp only [SevenColumn.lowDigit] at hvuq
      omega
    · have hvu1 : vu=1 := by
        simp only [SevenColumn.carry] at hvc
        omega
      rw [hvu1] at hvuq
      simp only [SevenColumn.lowDigit] at hvuq
      omega
  have hbcases : b=0 ∨ b=4 ∨ b=5 := by
    simp only [SevenColumn.lowDigit] at hbv
    omega
  have hy8 : y≤8 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hyc hyb
    omega
  have hycases : y=0 ∨ y=2 := by
    simp only [SevenColumn.lowDigit] at hyb
    omega
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hzc hzy
  omega



private theorem terminal_fifth_from_maps
    (V J : Nat) (hV : 5≤V) (hVJ : V+1=J)
    (z y b v u q r : Nat → Nat)
    (hz : Admissible V z) (hy : Admissible V y)
    (hb : Admissible V b) (hv : Admissible V v)
    (hu : Admissible J u) (hq : Admissible J q)
    (hzp : wordPrefix z 4=[1,5,9,12])
    (hyp : wordPrefix y 4=[2,11,9,5])
    (hbp : wordPrefix b 4=[5,2,9,11])
    (hvp : wordPrefix v 4=[10,5,9,2])
    (hup : wordPrefix u 4=[1,6,14,11])
    (hqp : wordPrefix q 4=[2,13,9,q 3])
    (hqsmall : q 3≤3) (hrsmall : r 3≤7)
    (hzn : DecimalDigits.carry z V=0)
    (hyn : DecimalDigits.carry y V=0)
    (hbn : DecimalDigits.carry b V=0)
    (hvg : DecimalDigits.carry v V=1)
    (hun : DecimalDigits.carry u J=0)
    (hqn : DecimalDigits.carry q J=0)
    (hzy : ∀ i, i<V → nextColumns z V i=y i)
    (hyb : ∀ i, i<V → nextColumns y V i=b i)
    (hbv : ∀ i, i<V → nextColumns b V i=v i)
    (hvu : ∀ i, i<J → nextColumns v V i=u i)
    (huq : ∀ i, i<J → nextColumns u J i=q i)
    (hqr : ∀ i, i<J → nextColumns q J i=r i)
    (hune : u 4≠9) :
    (z 4=9 ∨ z 4=10) ∧
      DecimalDigits.carry z (V-4)=1 ∧
      DecimalDigits.carry y (V-4)=0 ∧
      DecimalDigits.carry b (V-4)=0 := by
  obtain ⟨_hz2,hz3,hzc3,hzc4⟩ := prefix_four_frame z 1 5 9 12 hzp
  obtain ⟨_hy2,hy3,hyc3,hyc4⟩ := prefix_four_frame y 2 11 9 5 hyp
  obtain ⟨_hb2,hb3,hbc3,hbc4⟩ := prefix_four_frame b 5 2 9 11 hbp
  obtain ⟨_hv2,hv3,_hvc3,hvc4⟩ := prefix_four_frame v 10 5 9 2 hvp
  obtain ⟨_hu2,hu3,huc3,huc4⟩ := prefix_four_frame u 1 6 14 11 hup
  obtain ⟨_hq2,_hq3,hqc3,_hqc4⟩ := prefix_four_frame q 2 13 9 (q 3) hqp
  change DecimalDigits.carry z 3=0 at hzc3
  change DecimalDigits.carry z 4=1 at hzc4
  change DecimalDigits.carry y 3=1 at hyc3
  change DecimalDigits.carry y 4=0 at hyc4
  change DecimalDigits.carry b 3=0 at hbc3
  change DecimalDigits.carry b 4=1 at hbc4
  change DecimalDigits.carry v 4=0 at hvc4
  change DecimalDigits.carry u 3=1 at huc3
  change DecimalDigits.carry u 4=1 at huc4
  change DecimalDigits.carry q 3=1 at hqc3
  have hzr4 := DecimalDigits.carry_bounded z V hz.2.2.1 (V-4) (by omega)
  have hzr5 := DecimalDigits.carry_bounded z V hz.2.2.1 (V-5) (by omega)
  have hyr4 := DecimalDigits.carry_bounded y V hy.2.2.1 (V-4) (by omega)
  have hyr5 := DecimalDigits.carry_bounded y V hy.2.2.1 (V-5) (by omega)
  have hbr4 := DecimalDigits.carry_bounded b V hb.2.2.1 (V-4) (by omega)
  have hbr5 := DecimalDigits.carry_bounded b V hb.2.2.1 (V-5) (by omega)
  have hvr4 := DecimalDigits.carry_bounded v V hv.2.2.1 (V-4) (by omega)
  have hvr5 := DecimalDigits.carry_bounded v V hv.2.2.1 (V-5) (by omega)
  have hur4 := DecimalDigits.carry_bounded u J hu.2.2.1 (J-4) (by omega)
  have hur5 := DecimalDigits.carry_bounded u J hu.2.2.1 (J-5) (by omega)
  have hqr4 := DecimalDigits.carry_bounded q J hq.2.2.1 (J-4) (by omega)
  have hqr5 := DecimalDigits.carry_bounded q J hq.2.2.1 (J-5) (by omega)
  have hzo3 := nongrowing_emission z V 3 hz (by omega) hzn
  change nextColumns z V 3 =
    SevenColumn.lowDigit (z 3) (DecimalDigits.carry z 3) +
    SevenColumn.lowDigit (z 3) (DecimalDigits.carry z (V-4)) at hzo3
  rw [hzy 3 (by omega),hz3,hzc3,hy3] at hzo3
  have hzrev : DecimalDigits.carry z (V-4)=1 := by
    simp only [SevenColumn.lowDigit] at hzo3
    omega
  have hyo3 := nongrowing_emission y V 3 hy (by omega) hyn
  change nextColumns y V 3 =
    SevenColumn.lowDigit (y 3) (DecimalDigits.carry y 3) +
    SevenColumn.lowDigit (y 3) (DecimalDigits.carry y (V-4)) at hyo3
  rw [hyb 3 (by omega),hy3,hyc3,hb3] at hyo3
  have hyrev : DecimalDigits.carry y (V-4)=0 := by
    simp only [SevenColumn.lowDigit] at hyo3
    omega
  have hbo3 := nongrowing_emission b V 3 hb (by omega) hbn
  change nextColumns b V 3 =
    SevenColumn.lowDigit (b 3) (DecimalDigits.carry b 3) +
    SevenColumn.lowDigit (b 3) (DecimalDigits.carry b (V-4)) at hbo3
  rw [hbv 3 (by omega),hb3,hbc3,hv3] at hbo3
  have hbrev : DecimalDigits.carry b (V-4)=0 := by
    simp only [SevenColumn.lowDigit] at hbo3
    omega
  have huo3 := nongrowing_emission u J 3 hu (by omega) hun
  change nextColumns u J 3 =
    SevenColumn.lowDigit (u 3) (DecimalDigits.carry u 3) +
    SevenColumn.lowDigit (u 3) (DecimalDigits.carry u (J-4)) at huo3
  rw [huq 3 (by omega),hu3,huc3] at huo3
  have hqthree : q 3=3 := by
    simp only [SevenColumn.lowDigit] at huo3
    omega
  have hurev : DecimalDigits.carry u (J-4)=0 := by
    simp only [SevenColumn.lowDigit] at huo3
    omega
  have hqo3 := nongrowing_emission q J 3 hq (by omega) hqn
  change nextColumns q J 3 =
    SevenColumn.lowDigit (q 3) (DecimalDigits.carry q 3) +
    SevenColumn.lowDigit (q 3) (DecimalDigits.carry q (J-4)) at hqo3
  rw [hqr 3 (by omega),hqthree,hqc3] at hqo3
  have hqrev : DecimalDigits.carry q (J-4)=0 := by
    simp only [SevenColumn.lowDigit] at hqo3
    omega
  have hzt := reverse_frame z V 4 hz (by omega)
  change SevenColumn.carry (z 4) (DecimalDigits.carry z (V-5)) =
    DecimalDigits.carry z (V-4) at hzt
  have hyt := reverse_frame y V 4 hy (by omega)
  change SevenColumn.carry (y 4) (DecimalDigits.carry y (V-5)) =
    DecimalDigits.carry y (V-4) at hyt
  have hbt := reverse_frame b V 4 hb (by omega)
  change SevenColumn.carry (b 4) (DecimalDigits.carry b (V-5)) =
    DecimalDigits.carry b (V-4) at hbt
  have hvt := reverse_frame v V 4 hv (by omega)
  change SevenColumn.carry (v 4) (DecimalDigits.carry v (V-5)) =
    DecimalDigits.carry v (V-4) at hvt
  have hut := reverse_frame u J 4 hu (by omega)
  change SevenColumn.carry (u 4) (DecimalDigits.carry u (J-5)) =
    DecimalDigits.carry u (J-4) at hut
  have hqt := reverse_frame q J 4 hq (by omega)
  change SevenColumn.carry (q 4) (DecimalDigits.carry q (J-5)) =
    DecimalDigits.carry q (J-4) at hqt
  rw [hzrev] at hzt
  rw [hyrev] at hyt
  rw [hbrev] at hbt
  rw [hurev] at hut
  rw [hqrev] at hqt
  have hzo4 := nongrowing_emission z V 4 hz (by omega) hzn
  change nextColumns z V 4 =
    SevenColumn.lowDigit (z 4) (DecimalDigits.carry z 4) +
    SevenColumn.lowDigit (z 4) (DecimalDigits.carry z (V-5)) at hzo4
  rw [hzy 4 (by omega),hzc4] at hzo4
  have hyo4 := nongrowing_emission y V 4 hy (by omega) hyn
  change nextColumns y V 4 =
    SevenColumn.lowDigit (y 4) (DecimalDigits.carry y 4) +
    SevenColumn.lowDigit (y 4) (DecimalDigits.carry y (V-5)) at hyo4
  rw [hyb 4 (by omega),hyc4] at hyo4
  have hbo4 := nongrowing_emission b V 4 hb (by omega) hbn
  change nextColumns b V 4 =
    SevenColumn.lowDigit (b 4) (DecimalDigits.carry b 4) +
    SevenColumn.lowDigit (b 4) (DecimalDigits.carry b (V-5)) at hbo4
  rw [hbv 4 (by omega),hbc4] at hbo4
  have hvo4 := growing_emission v V 4 hv (by omega) (by decide) hvg
  change nextColumns v V 4 =
    SevenColumn.lowDigit (v 4) (DecimalDigits.carry v 4) +
    SevenColumn.lowDigit (v 3) (DecimalDigits.carry v (V-4)) at hvo4
  rw [hvu 4 (by omega),hvc4,hv3] at hvo4
  have huo4 := nongrowing_emission u J 4 hu (by omega) hun
  change nextColumns u J 4 =
    SevenColumn.lowDigit (u 4) (DecimalDigits.carry u 4) +
    SevenColumn.lowDigit (u 4) (DecimalDigits.carry u (J-5)) at huo4
  rw [huq 4 (by omega),huc4] at huo4
  have hcase := preceding_fifth_scalar
    (z 4) (y 4) (b 4) (v 4) (u 4) (q 4)
    (DecimalDigits.carry z (V-5)) (DecimalDigits.carry y (V-5))
    (DecimalDigits.carry b (V-5)) (DecimalDigits.carry v (V-5))
    (DecimalDigits.carry u (J-5)) (DecimalDigits.carry q (J-5))
    (DecimalDigits.carry v (V-4))
    (hz.2.2.1 4 (by omega)) (hy.2.2.1 4 (by omega))
    (hb.2.2.1 4 (by omega)) (hv.2.2.1 4 (by omega))
    (hu.2.2.1 4 (by omega)) (hq.2.2.1 4 (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hzt hyt hbt hvt hut hqt hzo4 hyo4 hbo4 hvo4 huo4 hune
  exact ⟨hcase,hzrev,hyrev,hbrev⟩


/-- The SAME three NG predecessors of the original C2 row are retained,
including all original NoOverflow records. The only new coefficient fact is
the fifth 9 or 10 on the earlier [1,5,9,12] row. -/
def OriginalC2NongrowingFifthHistory (t V : Nat) (v : Nat → Nat) : Prop :=
  OriginalC2NongrowingHistory (t-8) V v ∧
  ∃ b y z j, j<2 ∧
    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧
    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧
    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧
    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧
    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧
    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧
    DecimalDigits.carry (columnSum b V) (V-4)=0

theorem refine_original_c2_nongrowing_fifths
    (t L s J V : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalLowC2Attachment t L s J V p e f a h r q u v)
    (hpg : DecimalDigits.carry (columnSum p L) L=1)
    (hword : LowGrowthWord (nextColumns (columnSum p L) L) (L+1)) :
    OriginalC2NongrowingFifthHistory t V v := by
  have old := actual_ten_five_nine_two_history (t-8) V v
    history.fourth_source_width history.fourth history.fourth_prefix
  have hng := refine_original_low_c2_nongrowing_history
    t L s J V p e f a h r q u v history hpg hword old
  have hune := original_c2_u_fifth_not_nine
    t L s J V p e f a h r q u v history hpg hword
  obtain ⟨b,B,hb,hw,hbv,hBV,hbn,hbp,hbno,htail⟩ := hng.2
  subst B
  have ht9 : (t-8)-1=t-9 := by omega
  rw [ht9] at htail
  obtain ⟨y,Y,hY,z,Z,hZ⟩ := htail
  have hYV := hY.2.1
  subst Y
  have hZV := hZ.2.1
  subst Z
  have ht10 : (t-9)-1=t-10 := by omega
  rw [ht10] at hZ
  have hy := hY.1
  have hz := hZ.1
  have hycols := hY.2.2.2.1
  have hzcols := hZ.2.2.2.1
  have hyn := hY.2.2.2.2.1
  have hzn := hZ.2.2.2.2.1
  have hyp := hY.2.2.2.2.2.2.1
  have hzp := hZ.2.2.2.2.2.2.1
  have hframes := terminal_fifth_from_maps V J
    history.fourth_source_width history.fourth_step
    (columnSum z V) (columnSum y V) (columnSum b V)
    (columnSum v V) (columnSum u J) (columnSum q J) (columnSum r J)
    (canonical_admissible _ _ _ hz) (canonical_admissible _ _ _ hy)
    (canonical_admissible _ _ _ hb) (canonical_admissible _ _ _ history.fourth)
    (canonical_admissible _ _ _ history.third)
    (canonical_admissible _ _ _ history.second)
    hzp hyp hbp history.fourth_prefix history.third_prefix history.second_prefix
    history.second_small history.first_small hzn hyn hbn history.fourth_mode
    history.third_mode history.second_mode hzcols hycols hbv
    history.fourth_columns history.third_columns history.second_columns hune
  let j := columnSum z V 4-9
  have hj : j<2 := by
    dsimp [j]
    rcases hframes.1 with h9 | h10 <;> omega
  have hzfour : columnSum z V 4=9+j := by
    dsimp [j]
    rcases hframes.1 with h9 | h10 <;> omega
  have hzfive : wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] := by
    have h0 := congrArg (fun w : List Nat => w.getD 0 0) hzp
    have h1 := congrArg (fun w : List Nat => w.getD 1 0) hzp
    have h2 := congrArg (fun w : List Nat => w.getD 2 0) hzp
    have h3 := congrArg (fun w : List Nat => w.getD 3 0) hzp
    change columnSum z V 0=1 at h0
    change columnSum z V 1=5 at h1
    change columnSum z V 2=9 at h2
    change columnSum z V 3=12 at h3
    change [columnSum z V 0,columnSum z V 1,columnSum z V 2,
      columnSum z V 3,columnSum z V 4]=[1,5,9,12,9+j]
    rw [h0,h1,h2,h3,hzfour]
  exact ⟨hng,b,y,z,j,hj,
    ⟨hb,rfl,hw,hbv,hbn,history.fourth_prefix,hbp,hbno⟩,
    hY,hZ,hzfive,hframes.2.1,hframes.2.2.1,hframes.2.2.2⟩

#print axioms original_c2_u_fifth_not_nine
#print axioms refine_original_c2_nongrowing_fifths

end Actual196OneGrowthFirstHitSeventeenOriginalC2NongrowingFifths
