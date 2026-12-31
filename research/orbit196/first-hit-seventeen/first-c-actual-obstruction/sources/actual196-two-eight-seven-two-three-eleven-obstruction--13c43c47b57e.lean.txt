import P196.Actual196ElevenSixOneLowFourthObstruction
import P196.Actual196NineThirteenNineZeroSixthSurvivor

/-!
The remaining first C prefix is excluded on its SAME actual growing
predecessor. Widths6 and7 are discharged by reflection before using the
guarded D obstruction. The sixth source coefficient9 is retained and
forces its independent fourth bit zero; coefficient18 remains separate.
The final history endpoint consumes the entire old B/C/E witness tuple.
-/
namespace Actual196TwoEightSevenTwoThreeElevenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196NineThirteenNineZeroSixthEarlier
open Actual196NineThirteenNineZeroSixthSurvivor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem eleven_output_sixth_fields
    (d E m n : Nat) (hd : d<2) (hE : E<19) (hm : m<2) (hn : n<2)
    (hy : SevenColumn.carry (2+9*d) m=d)
    (hv : 11=lowDigit E d+lowDigit (2+9*d) m)
    (hr : SevenColumn.carry E n=m) :
    (E=9 ∨ E=18) ∧ (E=9 → d=0) := by
  have _hy_retained := hy
  have hcases : (d=0 ∧ E=9) ∨ E=18 := by
    have hd01 : d=0 ∨ d=1 := by omega
    have hm01 : m=0 ∨ m=1 := by omega
    change 11=(E+d)%10+(2+9*d+m)%10 at hv
    change (E+n)/10=m at hr
    rcases hd01 with hd0 | hd1
    · rcases hm01 with hm0 | hm1
      · rw [hd0,hm0] at hv
        change 11=E%10+2 at hv
        have hE9 : E=9 := by omega
        exact Or.inl ⟨hd0,hE9⟩
      · rw [hd0,hm1] at hv
        change 11=E%10+3 at hv
        rw [hm1] at hr
        have hE18 : E=18 := by omega
        exact Or.inr hE18
    · rcases hm01 with hm0 | hm1
      · rw [hd1,hm0] at hv
        change 11=(E+1)%10+1 at hv
        have hrem := Nat.mod_lt (E+1) (show 0<10 by decide)
        exact False.elim (by omega)
      · rw [hd1,hm1] at hv
        change 11=(E+1)%10+2 at hv
        rw [hm1] at hr
        have hE18 : E=18 := by omega
        exact Or.inr hE18
  rcases hcases with ⟨hd0,hE9⟩ | hE18
  · exact ⟨Or.inl hE9,fun _ => hd0⟩
  · exact ⟨Or.inr hE18,by intro hE9; omega⟩

private theorem two_eight_seven_two_three_eleven_g_source
    (s : List Nat) (h : OverflowTail [8,7,2,3,11] s 11 1 1) :
    ∃ a b c d E, a<2 ∧ b<2 ∧ c<2 ∧ d<2 ∧
      (E=9 ∨ E=18) ∧ (E=9 → d=0) ∧
      s=[6+9*a,1+9*b,1+9*c,2+9*d,E] := by
  obtain ⟨A,a,s1,hs0,hA,ha,hy0,hv0,tail0⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons h
  obtain ⟨B,b,s2,hs1,hB,hb,hy1,hv1,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail0
  obtain ⟨C,c,s3,hs2,hC,hc,hy2,hv2,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨D,d,s4,hs3,hD,hd,hy3,hv3,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  obtain ⟨E,m,s5,hs4,hE,hm,hy4,hv4,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail3
  obtain ⟨n,hn,hreverse⟩ := tail4.outer_carry
  obtain ⟨hAA,hAc⟩ := growing_source_balance
    2 6 1 A a b (by decide) (by decide) (by decide)
    hA ha hb hy0 hv0 hy1
  rw [hAc,hAA] at hv1
  rw [hAA] at hy1
  obtain ⟨hBB,hBc⟩ := growing_source_balance
    6 1 a B b c (by decide) (by decide) ha
    hB hb hc hy1 hv1 hy2
  rw [hAc,hBc,hBB] at hv2
  rw [hBB] at hy2
  obtain ⟨hCC,hCc⟩ := growing_source_balance
    1 1 b C c d (by decide) (by decide) hb
    hC hc hd hy2 hv2 hy3
  rw [hAc,hBc,hCc,hCC] at hv3
  rw [hCC] at hy3
  obtain ⟨hDD,hDc⟩ := growing_source_balance
    1 2 c D d m (by decide) (by decide) hc
    hD hd hm hy3 hv3 hy4
  rw [hAc,hBc,hCc,hDc,hDD] at hv4
  rw [hDD] at hy4
  obtain ⟨hEcases,hE9⟩ :=
    eleven_output_sixth_fields d E m n hd hE hm hn hy4 hv4 hreverse
  have hnil : s5=[] := by cases tail4; rfl
  refine ⟨a,b,c,d,E,ha,hb,hc,hd,hEcases,hE9,?_⟩
  rw [hs0,hs1,hs2,hs3,hs4,hnil,hAA,hBB,hCC,hDD]

theorem actual_two_eight_seven_two_three_eleven_impossible
    (t L : Nat) (x : Nat → Nat)
    (hL : 6≤L) (hx : Canonical (orbit 196 t) x L)
    (hp : wordPrefix (columnSum x L) 6=[2,8,7,2,3,11]) : False := by
  have hadm := canonical_admissible _ _ _ hx
  have h0 : columnSum x L 0=2 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 : columnSum x L 1=8 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h5 : columnSum x L 5=11 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  have hL8 : 8≤L := by
    by_cases hlarge : 8≤L
    · exact hlarge
    · have hcases : L=6 ∨ L=7 := by omega
      rcases hcases with h6 | h7
      · subst L
        have href := hadm.2.2.2.1 0 (by decide)
        change columnSum x 6 0=columnSum x 6 5 at href
        omega
      · subst L
        have href := hadm.2.2.2.1 1 (by decide)
        change columnSum x 7 1=columnSum x 7 5 at href
        omega
  have hp4 := congrArg (fun xs : List Nat => xs.take 4) hp
  change wordPrefix (columnSum x L) 4=[2,8,7,2+2*0] at hp4
  obtain ⟨e,K,he,_hK,_ht,hKL,_hwidth,hcols,hg⟩ :=
    actual_two_eight_seven_small_fourth_growing_predecessor
      t L 0 x hL (by decide) hx hp4
  have hip : wordPrefix (nextColumns (columnSum e K) K) 6=[2,8,7,2,3,11] := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5]=_
    rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega)]
    exact hp
  have frame := growing_prefix_frame 2 [8,7,2,3,11] (columnSum e K) K
    (canonical_admissible _ _ _ he) (by change 6≤K; omega) hg hip
  obtain ⟨a,b,c,d,E,ha,hb,hc,hd,hE,hE9,hshape⟩ :=
    two_eight_seven_two_three_eleven_g_source _ frame.2
  change segment (columnSum e K) 1 5=[6+9*a,1+9*b,1+9*c,2+9*d,E] at hshape
  have hfirst : columnSum e K 0=11 := frame.1
  have hpre : wordPrefix (columnSum e K) 6=[11,6+9*a,1+9*b,1+9*c,2+9*d,E] := by
    change columnSum e K 0 :: segment (columnSum e K) 1 5=_
    rw [hfirst,hshape]
  exact Actual196ElevenSixOneLowFourthObstruction.actual_eleven_six_one_low_fourth_high_sixth_impossible
    (t-1) K a b c d E e (by omega) ha hb hc hd hE hE9 he hpre

theorem four_sixteen_fourteen_zero_sixth_history_impossible
    (t L : Nat) (x : Nat → Nat)
    (old : FourSixteenFourteenZeroSixthEarlierHistory t L x) : False := by
  obtain ⟨c,K,_e,_H,hc,_hKL,hK,_ht,_hwidth,_hcols,_hmode,hcases,
    _he,_hH,_htE,_hHK,_hewidth,_hecols,_hemode⟩ := old
  rcases hcases with hfirst | hsecond
  · exact actual_two_eight_seven_two_three_eleven_impossible
      (t-1) K c hK hc hfirst.2
  · exact actual_two_eight_seven_four_thirteen_six_impossible
      (t-1) K c hK hc hsecond.2

#print axioms actual_two_eight_seven_two_three_eleven_impossible
#print axioms four_sixteen_fourteen_zero_sixth_history_impossible

end Actual196TwoEightSevenTwoThreeElevenObstruction
