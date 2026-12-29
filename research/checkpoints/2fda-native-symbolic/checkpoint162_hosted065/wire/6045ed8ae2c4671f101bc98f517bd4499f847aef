import P196.Actual196OneGrowthFirstHitSeventeenWordCoupling
import P196.Actual196OneGrowthFirstHitSeventeenLowFixedGrowing
import P196.Actual196OneGrowthFirstHitSeventeenLowLargeHistory
import P196.Actual196OneGrowthFirstHitSeventeenLowNineRefinement

/-!
A whole-word obstruction on the original low-second-seventeen attachment.
The original large source, its two NG rows, the actual [1,6,14,11] row,
and its C2 growing predecessor all remain the SAME supplied witnesses.

The fifth and sixth equations force the original word to have third
2+s, fourth 11 and fifth 4 or 5. Its two ordinary growing outputs then
have digit-weight sum at least ten, contradicting its original complete
LowGrowthWord. No new entrance, age, or original width premise is used.

The original C2 nongrowing arm and every unrelated first-hit arm remain.
The local frame utilities are specializations of the accepted folded API
and carry zero new mathematical credit.
-/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2GrowingExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow Agent124.FastPred
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196OneGrowthFirstHitPreimage Actual196OneGrowthFirstHitGrowingWindows
open Actual196OneGrowthFirstHitSeventeenRestriction
open Actual196OneGrowthFirstHitSeventeenBoundary
open Actual196OneGrowthFirstHitSeventeenLowFourths
open Actual196OneGrowthFirstHitSeventeenWordCoupling
open Actual196OneGrowthFirstHitSeventeenLowTerminalTwo
open Actual196OneGrowthFirstHitSeventeenLowFixedGrowing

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

private theorem actual_fixed_fifth_lower
    (t M : Nat) (b : Nat → Nat) (hM : 5 ≤ M)
    (hb : Canonical (orbit 196 t) b M)
    (hp : wordPrefix (columnSum b M) 4 = [9,15,12,9]) :
    2 ≤ columnSum b M 4 := by
  obtain ⟨e,K,p,u,r,he,_hp,_hu,hr,hK,_hKM,_hw,hcols,hg,hs,
      _hc1,_hc2,_hc3,_hc4,_htail⟩ :=
    actual_nine_fifteen_twelve_nine_growing_history t M b hM hb hp
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hs
  change q 3 = 3+9*r at h3
  have hrev := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
  have ho := growing_emission q K 4 ha (by omega) (by decide) hg
  rw [hcols 4 (by omega),h3] at ho
  have hl : 2 ≤ SevenColumn.lowDigit (3+9*r) (DecimalDigits.carry q (K-4)) := by
    have hc : r=0 ∨ r=1 := by omega
    rcases hc with h0 | h1
    · rw [h0]
      simp only [SevenColumn.lowDigit]
      omega
    · rw [h1]
      simp only [SevenColumn.lowDigit]
      omega
  omega

/-- These are the original actual rows after selecting the already retained
large boundary and its C2 branch. All five maps and original widths are kept.
No fifth or sixth bound is a field of this attachment. -/
structure OriginalLowC2Attachment
    (t L s J V : Nat)
    (p e f a h r q u v : Nat → Nat) : Prop where
  previous : SeventeenLowHistory t L s p e f a
  boundary : OneFourEarlier (t-3) L 0 J a h
  current_large : wordPrefix (columnSum h J) 4 =
    [10,12,18,columnSum h J 3]
  terminal_bound : columnSum h J 3 ≤ 15
  first : Canonical (orbit 196 (t-5)) r J
  first_small : columnSum r J 3 ≤ 7
  first_prefix : wordPrefix (columnSum r J) 4 =
    [5,6,9,columnSum r J 3]
  first_width : nextWidth (columnSum r J) J = J
  first_columns : ∀ i, i < J →
    nextColumns (columnSum r J) J i = columnSum h J i
  first_mode : DecimalDigits.carry (columnSum r J) J = 0
  second : Canonical (orbit 196 (t-6)) q J
  second_small : columnSum q J 3 ≤ 3
  second_prefix : wordPrefix (columnSum q J) 4 =
    [2,13,9,columnSum q J 3]
  second_width : nextWidth (columnSum q J) J = J
  second_columns : ∀ i, i < J →
    nextColumns (columnSum q J) J i = columnSum r J i
  second_mode : DecimalDigits.carry (columnSum q J) J = 0
  third : Canonical (orbit 196 (t-7)) u J
  third_prefix : wordPrefix (columnSum u J) 4 = [1,6,14,11]
  third_width : nextWidth (columnSum u J) J = J
  third_columns : ∀ i, i < J →
    nextColumns (columnSum u J) J i = columnSum q J i
  third_mode : DecimalDigits.carry (columnSum u J) J = 0
  fourth : Canonical (orbit 196 (t-8)) v V
  fourth_source_width : 5 ≤ V
  fourth_step : V+1 = J
  fourth_prefix : wordPrefix (columnSum v V) 4 = [10,5,9,2]
  fourth_width : nextWidth (columnSum v V) V = J
  fourth_columns : ∀ i, i < J →
    nextColumns (columnSum v V) V i = columnSum u J i
  fourth_mode : DecimalDigits.carry (columnSum v V) V = 1

private theorem original_c2_fifth_sixth_false
    (B V J L s : Nat) (hB : 5 ≤ B) (hBV : B+1=V)
    (hVJ : V+1=J) (hJL : J+1=L) (hsbit : s<2)
    (b v u q r h a f e p : Nat → Nat)
    (hb : Admissible B b) (hv : Admissible V v)
    (hu : Admissible J u) (hq : Admissible J q)
    (hr : Admissible J r) (hh : Admissible J h)
    (ha : Admissible L a) (hf : Admissible L f)
    (he : Admissible L e) (hp : Admissible L p)
    (hbp : wordPrefix b 4=[9,15,12,9])
    (hvp : wordPrefix v 4=[10,5,9,2])
    (hup : wordPrefix u 4=[1,6,14,11])
    (hqp : wordPrefix q 4=[2,13,9,q 3]) (hqsmall : q 3≤3)
    (hrp : wordPrefix r 4=[5,6,9,r 3]) (hrsmall : r 3≤7)
    (hhp : wordPrefix h 4=[10,12,18,h 3]) (_hhsmall : h 3≤15)
    (hap : a 0=1 ∧ a 1=4 ∧ a 2=12)
    (hfp : f 0=2 ∧ f 1=9 ∧ f 2=5)
    (hep : e 0=4 ∧ e 1=18 ∧ e 2=10+s)
    (hpp : p 0=9 ∧ p 1=17 ∧ p 2=2+s)
    (hbg : DecimalDigits.carry b B=1)
    (hvg : DecimalDigits.carry v V=1)
    (hun : DecimalDigits.carry u J=0)
    (hqn : DecimalDigits.carry q J=0)
    (hrn : DecimalDigits.carry r J=0)
    (hhg : DecimalDigits.carry h J=1)
    (han : DecimalDigits.carry a L=0)
    (hfn : DecimalDigits.carry f L=0)
    (hen : DecimalDigits.carry e L=0)
    (hpg : DecimalDigits.carry p L=1)
    (hbv : ∀ i, i<V → nextColumns b B i=v i)
    (hvu : ∀ i, i<J → nextColumns v V i=u i)
    (huq : ∀ i, i<J → nextColumns u J i=q i)
    (hqr : ∀ i, i<J → nextColumns q J i=r i)
    (hrh : ∀ i, i<J → nextColumns r J i=h i)
    (hha : ∀ i, i<L → nextColumns h J i=a i)
    (haf : ∀ i, i<L → nextColumns a L i=f i)
    (hfe : ∀ i, i<L → nextColumns f L i=e i)
    (hepmap : ∀ i, i<L → nextColumns e L i=p i)
    (hbfifth : 2≤b 4)
    (hword : LowGrowthWord (nextColumns p L) (L+1)) : False := by
  obtain ⟨hb2,hb3,hbc3,hbc4⟩ := prefix_four_frame b 9 15 12 9 hbp
  obtain ⟨_hv2,hv3,_hvc3,hvc4⟩ := prefix_four_frame v 10 5 9 2 hvp
  obtain ⟨_hu2,hu3,huc3,huc4⟩ := prefix_four_frame u 1 6 14 11 hup
  obtain ⟨_hq2,_hq3,hqc3,hqc4⟩ := prefix_four_frame q 2 13 9 (q 3) hqp
  obtain ⟨_hr2,_hr3,hrc3,hrc4⟩ := prefix_four_frame r 5 6 9 (r 3) hrp
  obtain ⟨hh2,_hh3,hhc3,hhc4⟩ := prefix_four_frame h 10 12 18 (h 3) hhp
  change DecimalDigits.carry b 3=1 at hbc3
  change DecimalDigits.carry b 4=1 at hbc4
  change DecimalDigits.carry v 4=0 at hvc4
  change DecimalDigits.carry u 3=1 at huc3
  change DecimalDigits.carry u 4=1 at huc4
  change DecimalDigits.carry q 3=1 at hqc3
  change DecimalDigits.carry r 3=0 at hrc3
  change DecimalDigits.carry h 3=1 at hhc3
  have hbr3 := DecimalDigits.carry_bounded b B hb.2.2.1 (B-3) (by omega)
  have hbr4 := DecimalDigits.carry_bounded b B hb.2.2.1 (B-4) (by omega)
  have hbr5 := DecimalDigits.carry_bounded b B hb.2.2.1 (B-5) (by omega)
  have hbt3 := reverse_frame b B 3 hb (by omega)
  change SevenColumn.carry (b 3) (DecimalDigits.carry b (B-4)) =
    DecimalDigits.carry b (B-3) at hbt3
  have hbt4 := reverse_frame b B 4 hb (by omega)
  change SevenColumn.carry (b 4) (DecimalDigits.carry b (B-5)) =
    DecimalDigits.carry b (B-4) at hbt4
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
  have hvfour_bound := hv.2.2.1 4 (by omega)
  have hbo3 := growing_emission b B 3 hb (by omega) (by decide) hbg
  rw [hbv 3 (by omega)] at hbo3
  have hbo4 := growing_emission b B 4 hb (by omega) (by decide) hbg
  rw [hbv 4 (by omega)] at hbo4
  have hvo4 := growing_emission v V 4 hv (by omega) (by decide) hvg
  rw [hvu 4 (by omega)] at hvo4
  have hvo5 := growing_emission v V 5 hv (by omega) (by decide) hvg
  rw [hvu 5 (by omega)] at hvo5
  have huo3 := nongrowing_emission u J 3 hu (by omega) hun
  rw [huq 3 (by omega)] at huo3
  change q 3 =
    SevenColumn.lowDigit (u 3) (DecimalDigits.carry u 3) +
    SevenColumn.lowDigit (u 3) (DecimalDigits.carry u (J-4)) at huo3
  have huo4 := nongrowing_emission u J 4 hu (by omega) hun
  rw [huq 4 (by omega)] at huo4
  change q 4 =
    SevenColumn.lowDigit (u 4) (DecimalDigits.carry u 4) +
    SevenColumn.lowDigit (u 4) (DecimalDigits.carry u (J-5)) at huo4
  have huo5 := nongrowing_emission u J 5 hu (by omega) hun
  rw [huq 5 (by omega)] at huo5
  change q 5 =
    SevenColumn.lowDigit (u 5) (DecimalDigits.carry u 5) +
    SevenColumn.lowDigit (u 5) (DecimalDigits.carry u (J-6)) at huo5
  have hqo3 := nongrowing_emission q J 3 hq (by omega) hqn
  rw [hqr 3 (by omega)] at hqo3
  change r 3 =
    SevenColumn.lowDigit (q 3) (DecimalDigits.carry q 3) +
    SevenColumn.lowDigit (q 3) (DecimalDigits.carry q (J-4)) at hqo3
  have hqo4 := nongrowing_emission q J 4 hq (by omega) hqn
  rw [hqr 4 (by omega)] at hqo4
  change r 4 =
    SevenColumn.lowDigit (q 4) (DecimalDigits.carry q 4) +
    SevenColumn.lowDigit (q 4) (DecimalDigits.carry q (J-5)) at hqo4
  have hqo5 := nongrowing_emission q J 5 hq (by omega) hqn
  rw [hqr 5 (by omega)] at hqo5
  change r 5 =
    SevenColumn.lowDigit (q 5) (DecimalDigits.carry q 5) +
    SevenColumn.lowDigit (q 5) (DecimalDigits.carry q (J-6)) at hqo5
  have hro3 := nongrowing_emission r J 3 hr (by omega) hrn
  rw [hrh 3 (by omega)] at hro3
  change h 3 =
    SevenColumn.lowDigit (r 3) (DecimalDigits.carry r 3) +
    SevenColumn.lowDigit (r 3) (DecimalDigits.carry r (J-4)) at hro3
  have hro4 := nongrowing_emission r J 4 hr (by omega) hrn
  rw [hrh 4 (by omega)] at hro4
  change h 4 =
    SevenColumn.lowDigit (r 4) (DecimalDigits.carry r 4) +
    SevenColumn.lowDigit (r 4) (DecimalDigits.carry r (J-5)) at hro4
  have hro5 := nongrowing_emission r J 5 hr (by omega) hrn
  rw [hrh 5 (by omega)] at hro5
  change h 5 =
    SevenColumn.lowDigit (r 5) (DecimalDigits.carry r 5) +
    SevenColumn.lowDigit (r 5) (DecimalDigits.carry r (J-6)) at hro5
  have hho3 := growing_emission h J 3 hh (by omega) (by decide) hhg
  rw [hha 3 (by omega)] at hho3
  have hho4 := growing_emission h J 4 hh (by omega) (by decide) hhg
  rw [hha 4 (by omega)] at hho4
  have hho5 := growing_emission h J 5 hh (by omega) (by decide) hhg
  rw [hha 5 (by omega)] at hho5
  have hao3 := nongrowing_emission a L 3 ha (by omega) han
  rw [haf 3 (by omega)] at hao3
  change f 3 =
    SevenColumn.lowDigit (a 3) (DecimalDigits.carry a 3) +
    SevenColumn.lowDigit (a 3) (DecimalDigits.carry a (L-4)) at hao3
  have hao4 := nongrowing_emission a L 4 ha (by omega) han
  rw [haf 4 (by omega)] at hao4
  change f 4 =
    SevenColumn.lowDigit (a 4) (DecimalDigits.carry a 4) +
    SevenColumn.lowDigit (a 4) (DecimalDigits.carry a (L-5)) at hao4
  have hao5 := nongrowing_emission a L 5 ha (by omega) han
  rw [haf 5 (by omega)] at hao5
  change f 5 =
    SevenColumn.lowDigit (a 5) (DecimalDigits.carry a 5) +
    SevenColumn.lowDigit (a 5) (DecimalDigits.carry a (L-6)) at hao5
  have hfo3 := nongrowing_emission f L 3 hf (by omega) hfn
  rw [hfe 3 (by omega)] at hfo3
  change e 3 =
    SevenColumn.lowDigit (f 3) (DecimalDigits.carry f 3) +
    SevenColumn.lowDigit (f 3) (DecimalDigits.carry f (L-4)) at hfo3
  have hfo4 := nongrowing_emission f L 4 hf (by omega) hfn
  rw [hfe 4 (by omega)] at hfo4
  change e 4 =
    SevenColumn.lowDigit (f 4) (DecimalDigits.carry f 4) +
    SevenColumn.lowDigit (f 4) (DecimalDigits.carry f (L-5)) at hfo4
  have heo3 := nongrowing_emission e L 3 he (by omega) hen
  rw [hepmap 3 (by omega)] at heo3
  change p 3 =
    SevenColumn.lowDigit (e 3) (DecimalDigits.carry e 3) +
    SevenColumn.lowDigit (e 3) (DecimalDigits.carry e (L-4)) at heo3
  have heo4 := nongrowing_emission e L 4 he (by omega) hen
  rw [hepmap 4 (by omega)] at heo4
  change p 4 =
    SevenColumn.lowDigit (e 4) (DecimalDigits.carry e 4) +
    SevenColumn.lowDigit (e 4) (DecimalDigits.carry e (L-5)) at heo4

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
  have hufour_upper : u 4≤9 := by
    simp only [SevenColumn.carry] at hut4
    omega
  have hqfour_upper : q 4≤9 := by
    simp only [SevenColumn.carry] at hqt4
    omega
  rw [hv3,hb3,hb2,hbc3] at hbo3
  have hbrev3 : DecimalDigits.carry b (B-3)=0 := by
    simp only [SevenColumn.lowDigit] at hbo3
    omega
  rw [hb3,hbrev3] at hbt3
  have hbrev4 : DecimalDigits.carry b (B-4)=0 := by
    simp only [SevenColumn.carry] at hbt3
    omega
  rw [hbrev4] at hbt4
  have hbfour_upper : b 4≤9 := by
    simp only [SevenColumn.carry] at hbt4
    omega
  rw [hbc4,hb3,hbrev4] at hbo4
  rw [hvc4,hv3] at hvo4
  have hbfour_ne_nine : b 4≠9 := by
    intro h9
    rw [h9] at hbo4
    have hvnine : v 4=9 := by simpa only [SevenColumn.lowDigit] using hbo4
    rw [hvnine] at hvo4
    simp only [SevenColumn.lowDigit] at hvo4
    omega
  have hbfour_le_eight : b 4≤8 := by omega
  have hvfour_eq : v 4=b 4+10 := by
    simp only [SevenColumn.lowDigit] at hbo4
    omega
  have hvfour_lower : 12≤v 4 := by omega
  have hvrev4 : DecimalDigits.carry v (V-4)=1 := by
    simp only [SevenColumn.carry] at hvt4
    omega
  rw [hvrev4] at hvo4
  have hufour_eq : u 4=b 4+3 := by
    simp only [SevenColumn.lowDigit] at hvo4
    omega
  have hufour_lower : 5≤u 4 := by omega
  rw [huc4] at huo4
  have hufour : u 4=9 := by
    by_cases h9 : u 4=9
    · exact h9
    · have h8 : u 4≤8 := by omega
      simp only [SevenColumn.lowDigit] at huo4
      omega
  have hurev5 : DecimalDigits.carry u (J-5)=0 := by
    rw [hufour] at hut4
    simp only [SevenColumn.carry] at hut4
    omega
  rw [hufour,hurev5] at huo4
  have hqfour : q 4=9 := by simpa only [SevenColumn.lowDigit] using huo4
  have hqrev5 : DecimalDigits.carry q (J-5)=0 := by
    rw [hqfour] at hqt4
    simp only [SevenColumn.carry] at hqt4
    omega
  have hbfour : b 4=6 := by omega
  have hvfour : v 4=16 := by omega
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

  have hvc5 : DecimalDigits.carry v 5=1 := by
    change (v 4+DecimalDigits.carry v 4)/10=1
    rw [hvfour,hvc4]
  have huc5 : DecimalDigits.carry u 5=1 := by
    change (u 4+DecimalDigits.carry u 4)/10=1
    rw [hufour,huc4]
  have hqc5 : DecimalDigits.carry q 5=0 := by
    change (q 4+DecimalDigits.carry q 4)/10=0
    rw [hqfour,hqc4]
  have hrc5 : DecimalDigits.carry r 5=1 := by
    change (r 4+DecimalDigits.carry r 4)/10=1
    rw [hrfour,hrc4]
  rw [hvc5,hvfour] at hvo5
  have husix_lower : 6≤u 5 := by
    have hlow : 6≤SevenColumn.lowDigit 16 (DecimalDigits.carry v (V-5)) := by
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


private theorem original_low_c2_growing_attachment_false
    (t L s J V B : Nat) (p e f a h r q u v b : Nat → Nat)
    (history : OriginalLowC2Attachment t L s J V p e f a h r q u v)
    (hb : Canonical (orbit 196 (t-9)) b B) (hB : 5≤B) (hBV : B+1=V)
    (hbg : DecimalDigits.carry (columnSum b B) B=1)
    (hbp : wordPrefix (columnSum b B) 4=[9,15,12,9])
    (hbv : ∀ i, i<V →
      nextColumns (columnSum b B) B i=columnSum v V i)
    (hpg : DecimalDigits.carry (columnSum p L) L=1)
    (hword : LowGrowthWord (nextColumns (columnSum p L) L) (L+1)) : False := by
  have hbfifth := actual_fixed_fifth_lower (t-9) B b hB hb hbp
  exact original_c2_fifth_sixth_false B V J L s hB hBV
    history.fourth_step history.boundary.width_step history.previous.bit
    (columnSum b B) (columnSum v V) (columnSum u J) (columnSum q J)
    (columnSum r J) (columnSum h J) (columnSum a L) (columnSum f L)
    (columnSum e L) (columnSum p L)
    (canonical_admissible _ _ _ hb)
    (canonical_admissible _ _ _ history.fourth)
    (canonical_admissible _ _ _ history.third)
    (canonical_admissible _ _ _ history.second)
    (canonical_admissible _ _ _ history.first)
    (canonical_admissible _ _ _ history.boundary.earlier)
    (canonical_admissible _ _ _ history.previous.third)
    (canonical_admissible _ _ _ history.previous.second)
    (canonical_admissible _ _ _ history.previous.first)
    (canonical_admissible _ _ _ history.previous.current)
    hbp history.fourth_prefix history.third_prefix
    history.second_prefix history.second_small
    history.first_prefix history.first_small
    history.current_large history.terminal_bound
    history.previous.third_prefix history.previous.second_prefix
    history.previous.first_prefix history.previous.current_prefix
    hbg history.fourth_mode history.third_mode history.second_mode
    history.first_mode history.boundary.mode history.previous.third_mode
    history.previous.second_mode history.previous.first_mode hpg
    hbv history.fourth_columns history.third_columns history.second_columns
    history.first_columns history.boundary.columns history.previous.third_columns
    history.previous.second_columns history.previous.first_columns hbfifth hword

/-- The old complete C2 history is preserved, together with its SAME
nongrowing predecessor, all ports and its prior two-step history. -/
def OriginalC2NongrowingHistory (t V : Nat) (v : Nat → Nat) : Prop :=
  TenFiveNineTwoHistory t V v ∧
  ∃ b B, Canonical (orbit 196 (t-1)) b B ∧
    nextWidth (columnSum b B) B=V ∧
    (∀ i, i<V → nextColumns (columnSum b B) B i=columnSum v V i) ∧
    B=V ∧ DecimalDigits.carry (columnSum b B) B=0 ∧
    wordPrefix (columnSum b B) 4=[5,2,9,11] ∧
    SevenColumn.NoOverflow [10,5,9,2] (wordPrefix (columnSum b B) 4) 0 0 ∧
    FiveTwoNineElevenHistory (t-1) B b

theorem refine_original_low_c2_nongrowing_history
    (t L s J V : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalLowC2Attachment t L s J V p e f a h r q u v)
    (hpg : DecimalDigits.carry (columnSum p L) L=1)
    (hword : LowGrowthWord (nextColumns (columnSum p L) L) (L+1))
    (old : TenFiveNineTwoHistory (t-8) V v) :
    OriginalC2NongrowingHistory (t-8) V v := by
  refine ⟨old,?_⟩
  obtain ⟨_hv,_hp,b,B,hb,hw,hcols,hmodes⟩ := old
  rcases hmodes with hng | hg
  · obtain ⟨hBV,hn,hs,hno,hprev⟩ := hng
    exact ⟨b,B,hb,hw,hcols,hBV,hn,hs,hno,hprev⟩
  · obtain ⟨hBV,hB,hg,hp,_tail⟩ := hg
    have ht : (t-8)-1=t-9 := by omega
    have hb' : Canonical (orbit 196 (t-9)) b B := by
      simpa only [ht] using hb
    exact False.elim (original_low_c2_growing_attachment_false
      t L s J V B p e f a h r q u v b history hb' hB hBV hg hp hcols hpg hword)

/-- Complete selected large-boundary history. Both emitted-nine source
choices and every small terminal value remain. Only C=2 gains the proved
nongrowing refinement; the C=0/1 cases are unchanged. -/
def OriginalLargeBoundaryRefinement
    (t L s J : Nat) (p e f a h : Nat → Nat) : Prop :=
  SeventeenLowHistory t L s p e f a ∧
  OneFourEarlier (t-3) L 0 J a h ∧
  wordPrefix (columnSum h J) 4=[10,12,18,columnSum h J 3] ∧
  columnSum h J 3≤15 ∧
  ∃ r q u4 v4,
    u4≤7 ∧ columnSum h J 3/2=u4 ∧ v4≤3 ∧
    (Canonical (orbit 196 (t-5)) r J ∧
      nextWidth (columnSum r J) J=J ∧
      (∀ i, i<J → nextColumns (columnSum r J) J i=columnSum h J i) ∧
      DecimalDigits.carry (columnSum r J) J=0 ∧
      wordPrefix (columnSum r J) 4=[5,6,9,u4]) ∧
    (Canonical (orbit 196 (t-6)) q J ∧
      nextWidth (columnSum q J) J=J ∧
      (∀ i, i<J → nextColumns (columnSum q J) J i=columnSum r J i) ∧
      DecimalDigits.carry (columnSum q J) J=0 ∧
      wordPrefix (columnSum q J) 4=[2,13,9,v4]) ∧
    ∃ u A U4, Canonical (orbit 196 (t-7)) u J ∧
      nextWidth (columnSum u J) J=J ∧
      (∀ i, i<J → nextColumns (columnSum u J) J i=columnSum q J i) ∧
      DecimalDigits.carry (columnSum u J) J=0 ∧
      wordPrefix (columnSum u J) 4=[1,6,A,U4] ∧ (v4=3 → U4=11) ∧
      ((A=9 ∧ 10≤U4 ∧ U4≤11) ∨
       (A=14 ∧ ∃ v V C, Canonical (orbit 196 (t-8)) v V ∧
         5≤V ∧ V+1=J ∧ nextWidth (columnSum v V) V=J ∧
         (∀ i, i<J → nextColumns (columnSum v V) V i=columnSum u J i) ∧
         DecimalDigits.carry (columnSum v V) V=1 ∧
         C≤2 ∧ U4=C+9 ∧ (v4=3 → C=2) ∧
         wordPrefix (columnSum v V) 4=[10,5,9,C] ∧
         SevenColumn.OverflowTail [6,14,U4]
           (segment (columnSum v V) 1 3) 10 1 1 ∧
         (C=2 → OriginalC2NongrowingHistory (t-8) V v)))

theorem actual_original_large_boundary_c2_refinement
    (t L s J : Nat) (p e f a h : Nat → Nat)
    (history : SeventeenLowHistory t L s p e f a)
    (boundary : OneFourEarlier (t-3) L 0 J a h)
    (hlarge : wordPrefix (columnSum h J) 4=[10,12,18,columnSum h J 3])
    (hterminal : columnSum h J 3≤15)
    (hpg : DecimalDigits.carry (columnSum p L) L=1)
    (hword : LowGrowthWord (nextColumns (columnSum p L) L) (L+1)) :
    OriginalLargeBoundaryRefinement t L s J p e f a h := by
  have htimeH : (t-3)-1=t-4 := by omega
  have hh : Canonical (orbit 196 (t-4)) h J := by
    simpa only [htimeH] using boundary.earlier
  obtain ⟨r,q,u4,v4,hu4,hhalf,hv4,hr,hq⟩ :=
    Actual196OneGrowthFirstHitSeventeenLowLargeHistory.actual_ten_twelve_eighteen_small_history
      (t-4) J (columnSum h J 3) h boundary.source_width hterminal hh hlarge
  obtain ⟨hr,hrw,hrcols,hrn,hrp⟩ := hr
  obtain ⟨hq,hqw,hqcols,hqn,hqp⟩ := hq
  have htimeR : (t-4)-1=t-5 := by omega
  have htimeQ : (t-4)-2=t-6 := by omega
  rw [htimeR] at hr
  rw [htimeQ] at hq
  obtain ⟨u,A,U4,hu,huw,hucols,hun,hup,hv3,hchoices⟩ :=
    Actual196OneGrowthFirstHitSeventeenLowNineRefinement.actual_two_thirteen_nine_small_refinement
      (t-6) J v4 q boundary.source_width hv4 hq hqp
  have htimeU : (t-6)-1=t-7 := by omega
  rw [htimeU] at hu
  refine ⟨history,boundary,hlarge,hterminal,r,q,u4,v4,hu4,hhalf,hv4,
    ⟨hr,hrw,hrcols,hrn,hrp⟩,⟨hq,hqw,hqcols,hqn,hqp⟩,?_⟩
  refine ⟨u,A,U4,hu,huw,hucols,hun,hup,hv3,?_⟩
  rcases hchoices with hsmall | hlargeChoice
  · exact Or.inl hsmall
  · obtain ⟨hA,v,V,C,hv,hV,hVJ,hvw,hvcols,hvg,hC,hU4,hvC,hvp,htail⟩ :=
      hlargeChoice
    have htimeV : (t-6)-2=t-8 := by omega
    rw [htimeV] at hv
    refine Or.inr ⟨hA,v,V,C,hv,hV,hVJ,hvw,hvcols,hvg,hC,hU4,hvC,hvp,htail,?_⟩
    intro hC2
    have hU11 : U4=11 := by omega
    have hprefixV : wordPrefix (columnSum v V) 4=[10,5,9,2] := by
      simpa only [hC2] using hvp
    have hprefixU : wordPrefix (columnSum u J) 4=[1,6,14,11] := by
      simpa only [hA,hU11] using hup
    have hr3 := congrArg (fun w : List Nat => w.getD 3 0) hrp
    have hq3 := congrArg (fun w : List Nat => w.getD 3 0) hqp
    change columnSum r J 3=u4 at hr3
    change columnSum q J 3=v4 at hq3
    have attachment : OriginalLowC2Attachment t L s J V p e f a h r q u v :=
      { previous := history
        boundary := boundary
        current_large := hlarge
        terminal_bound := hterminal
        first := hr
        first_small := by omega
        first_prefix := by simpa only [hr3] using hrp
        first_width := hrw
        first_columns := hrcols
        first_mode := hrn
        second := hq
        second_small := by omega
        second_prefix := by simpa only [hq3] using hqp
        second_width := hqw
        second_columns := hqcols
        second_mode := hqn
        third := hu
        third_prefix := hprefixU
        third_width := huw
        third_columns := hucols
        third_mode := hun
        fourth := hv
        fourth_source_width := hV
        fourth_step := hVJ
        fourth_prefix := hprefixV
        fourth_width := hvw
        fourth_columns := hvcols
        fourth_mode := hvg }
    have old := actual_ten_five_nine_two_history (t-8) V v hV hv hprefixV
    exact refine_original_low_c2_nongrowing_history
      t L s J V p e f a h r q u v attachment hpg hword old

/-- Every prior incoming alternative remains. This field only refines the
large boundary selected from the SAME original low history. -/
structure IncomingSeventeenLargeC2Refined
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenWordCoupled t W L K g d p
  large_c2 : GrowingEarlier W K p g →
    ∀ s e f a J h,
      SeventeenLowHistory (t-2) K s p e f a →
      OneFourEarlier ((t-2)-3) K 0 J a h →
      wordPrefix (columnSum h J) 4=[10,12,18,columnSum h J 3] →
      columnSum h J 3≤15 →
      OriginalLargeBoundaryRefinement (t-2) K s J p e f a h

theorem incoming_seventeen_large_c2_refined
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenWordCoupled t W L K g d p) :
    IncomingSeventeenLargeC2Refined t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s e f a J h history boundary hlarge hterminal
  have hbase : IncomingSeventeenRestricted t W L K g d p :=
    old.previous.previous.previous.previous
  have hcurrent : IncomingPredecessor t W L g d p K :=
    hbase.previous.previous.previous.previous.previous.previous.previous.previous
  have hword : LowGrowthWord (nextColumns (columnSum p K) K) (K+1) := by
    rw [hg.width]
    exact hcurrent.complete_source_language
  exact actual_original_large_boundary_c2_refinement
    (t-2) K s J p e f a h history boundary hlarge hterminal hg.mode hword

/-- Only the original FirstHitSegment is supplied. No new entry, time,
width, predecessor, or extra column-value hypothesis is required. -/
theorem first_hit_k1_seventeen_large_c2_refined
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenLargeC2Refined t W L K g d p := by
  obtain ⟨p,K,h⟩ := first_hit_k1_seventeen_word_coupled t W L g d hseg
  exact ⟨p,K,incoming_seventeen_large_c2_refined t W L K g d p h⟩

#print axioms refine_original_low_c2_nongrowing_history
#print axioms actual_original_large_boundary_c2_refinement
#print axioms incoming_seventeen_large_c2_refined
#print axioms first_hit_k1_seventeen_large_c2_refined

end Actual196OneGrowthFirstHitSeventeenOriginalC2GrowingExclusion
