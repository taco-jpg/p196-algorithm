import P196.Actual196TwoFourteenPZeroAOneCorrelatedAncestry

/-!
The SAME surviving [11,9,2,8+e+9*v] row has a nongrowing predecessor.
Both source-nine alternatives are retained. Only the actual [5,14,10,18]
alternative is excluded, using its two genuine incoming modes. The complete
original correlated ancestry, actual canonical rows, and carry ports remain.
No orbit-membership claim follows from the separate supplied forward packets.
-/
namespace Actual196TwoFourteenPZeroAOne

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice (nongrowing_eighteen_upper_one_impossible)
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem nine_lower_zero_upper_one_cases
    (a z : Nat) (_ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 9 = lowDigit a 0 + lowDigit a z) :
    (a = 9 ∧ z = 1 ∧ SevenColumn.carry a 0 = 0) ∨
    (a = 14 ∧ z = 1 ∧ SevenColumn.carry a 0 = 1) := by
  have hdiv0 := Nat.mod_add_div a 10
  have hdiv1 := Nat.mod_add_div (a+z) 10
  change (a+z)/10 = 1 at hy
  change 9 = a%10+(a+z)%10 at hv
  have hcases : a = 9 ∨ a = 14 := by omega
  rcases hcases with h9 | h14
  · exact Or.inl ⟨h9,by omega,by rw [h9]; rfl⟩
  · exact Or.inr ⟨h14,by omega,by rw [h14]; rfl⟩

def ElevenNineTwoNineFourth (e v w : Nat) : Prop :=
  (v = 0 ∧ ((e = 0 ∧ w = 3) ∨ (e = 1 ∧ (w = 4 ∨ w = 9)))) ∨
    (v = 1 ∧ w = 8)

def ElevenNineTwoNongrowingCases (e v : Nat) (s : List Nat) : Prop :=
  (∃ w, s = [5,9,11,w] ∧ ElevenNineTwoNineFourth e v w) ∨
    s = [5,14,10,if v = 0 then 13+e else 18]

theorem eleven_nine_two_nongrowing_cases
    (e v : Nat) (he : e < 2) (hv : v < 2) (s : List Nat)
    (h : NoOverflow [11,9,2,8+e+9*v] s 0 0) :
    ElevenNineTwoNongrowingCases e v s := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 11 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A = 5 := by simpa using heq0
  have hp1 : p = 1 := by simpa using hport0
  rw [hlow0,hp1] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have hcases := nine_lower_zero_upper_one_cases B q hB hq hy1 hv1
  rcases hcases with ⟨h1,hq1,hlow1⟩ | ⟨h1,hq1,hlow1⟩
  · rw [hlow1,hq1] at tail1
    obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 2 C 0 1 r
      (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
    have h2 : C = 11 := by simpa using heq2
    have hr0 : r = 0 := by simpa using hport2
    rw [hlow2,hr0] at tail2
    obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    have hdiv0 := Nat.mod_add_div (D+1) 10
    have hdiv1 := Nat.mod_add_div (D+n) 10
    change (D+n)/10 = 0 at hy3
    change 8+e+9*v = (D+1)%10+(D+n)%10 at hv3
    have hfourth : ElevenNineTwoNineFourth e v D := by
      have hecases : e = 0 ∨ e = 1 := by omega
      have hvcases : v = 0 ∨ v = 1 := by omega
      rcases hvcases with hvzero | hvone
      · left
        refine ⟨hvzero,?_⟩
        rcases hecases with hezero | heone
        · exact Or.inl ⟨hezero,by omega⟩
        · exact Or.inr ⟨heone,by omega⟩
      · right
        refine ⟨hvone,?_⟩
        rcases hecases with hezero | heone <;> omega
    cases tail3
    left
    refine ⟨D,?_,hfourth⟩
    rw [hs0,hs1,hs2,hs3,h0,h1,h2]
  · rw [hlow1,hq1] at tail1
    obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 2 C 1 1 r
      (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
    have h2 : C = 10 := by simpa using heq2
    have hr1 : r = 1 := by simpa using hport2
    rw [hlow2,hr1] at tail2
    obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    have hdiv0 := Nat.mod_add_div (D+1) 10
    have hdiv1 := Nat.mod_add_div (D+n) 10
    change (D+n)/10 = 1 at hy3
    change 8+e+9*v = (D+1)%10+(D+n)%10 at hv3
    have hfourth : D = if v = 0 then 13+e else 18 := by
      have hecases : e = 0 ∨ e = 1 := by omega
      by_cases hvzero : v = 0
      · rw [if_pos hvzero]
        rcases hecases with hezero | heone <;> omega
      · rw [if_neg hvzero]
        rcases hecases with hezero | heone <;> omega
    cases tail3
    right
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,hfourth]

theorem five_fourteen_ten_growing_upper
    (w : Nat) (s : List Nat) (h : OverflowTail [14,10,w] s 14 1 1) :
    w ≤ 11 := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,_hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,_hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  have hdiv := Nat.mod_add_div (A+1) 10
  change 14 = (A+1)%10+(14+p)%10 at hv0
  change (A+q)/10 = p at hy1
  have hmod : (14+p)%10 = 4+p := by omega
  rw [hmod] at hv0
  have hp1 : p = 1 := by omega
  have hA18 : A = 18 := by omega
  rw [hA18,hp1] at hy1
  rw [hA18] at hv1 tail1
  change 10 = lowDigit B 1 + lowDigit 18 q at hv1
  obtain ⟨C,r,_s3,_hs2,_hC,hr,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨hBsource,hBlow⟩ := growing_source_balance 9 1 1 B q r
    (by decide) (by decide) (by decide) hB hq hr hy1 hv1 hy2
  change w = lowDigit C (SevenColumn.carry B 1) + lowDigit B r at hv2
  rw [hBlow,hBsource] at hv2
  rw [hBsource] at hy2
  exact (growing_output_bounds 1 q w C r hq hr hy2 hv2).2

theorem five_fourteen_ten_forward_nongrowing
    (w : Nat) (hw : 11 < w) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [5,14,10,w]) :
    DecimalDigits.carry q K = 0 := by
  apply short_forward_nongrowing 5 [14,10,w] (by decide) (by decide)
    (q := q) (K := K) (ha := ha) (hK := by change 4 ≤ K; exact hK) (hp := hp)
  intro s h
  have hbound := five_fourteen_ten_growing_upper w s h
  omega

theorem five_fourteen_ten_eighteen_nongrowing_impossible
    (s : List Nat) (h : NoOverflow [5,14,10,18] s 0 0) : False := by
  obtain ⟨A,p,_s1,_hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨_heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hp1 : p = 1 := by simpa using hport0
  rw [hlow0,hp1] at tail0
  obtain ⟨B,q,_s2,_hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨_heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 14 B 0 1 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have hq0 : q = 0 := by simpa using hport1
  rw [hlow1,hq0] at tail1
  obtain ⟨C,r,_s3,_hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨_heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 10 C 1 0 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
  have hr1 : r = 1 := by simpa using hport2
  rw [hlow2,hr1] at tail2
  obtain ⟨D,n,_s4,_hs3,hD,hn,hy3,hv3,_tail3⟩ := nongrowing_uncons tail2
  exact nongrowing_eighteen_upper_one_impossible D n hD hn hy3 hv3

theorem actual_five_fourteen_ten_eighteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,14,10,18]) : False := by
  obtain ⟨_e,_K,_he,_hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 5 14 10 18 d hL hd hp
      (five_fourteen_ten_forward_nongrowing 18 (by decide))
  exact five_fourteen_ten_eighteen_nongrowing_impossible _ hno

def ElevenNineTwoRefinedCases (e v : Nat) (s : List Nat) : Prop :=
  (∃ w, s = [5,9,11,w] ∧ ElevenNineTwoNineFourth e v w) ∨
    (v = 0 ∧ s = [5,14,10,13+e])

def ElevenNineTwoEarlierHistory
    (t L : Nat) (d : Nat → Nat) (e v n : Nat) : Prop :=
  ElevenNineTwoPorts (columnSum d L) L e v n ∧
    ∃ f K s, SameNongrowingFourStep t L d f K [11,9,2,8+e+9*v] s ∧
      ElevenNineTwoRefinedCases e v s

theorem actual_eleven_nine_two_history
    (t L e v n : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hports : ElevenNineTwoPorts (columnSum d L) L e v n) :
    ElevenNineTwoEarlierHistory t L d e v n := by
  have hkeep := hports
  obtain ⟨he,hv,_hn,_ho,_hc1,_hc2,_hc3,_hc4,_hr1,_hr2,_hr3,_hr4,
    hp,_hrel,_hboundary⟩ := hports
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [11,9,2,8+e+9*v] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha _hK hprefix
    have hhead := congrArg (fun s : List Nat => s.getD 0 0) hprefix
    change nextColumns q K 0 = 11 at hhead
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨f,K,hf,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 11 9 2 (8+e+9*v) d hL hd hp hmode
  have hcases := eleven_nine_two_nongrowing_cases e v he hv _ hno
  have hcurrent : ElevenNineTwoRefinedCases e v (wordPrefix (columnSum f K) 4) := by
    rcases hcases with hnine | hfourteen
    · exact Or.inl hnine
    · by_cases hvzero : v = 0
      · exact Or.inr ⟨hvzero,by simpa [hvzero] using hfourteen⟩
      · have hbad : wordPrefix (columnSum f K) 4 = [5,14,10,18] := by
          simpa [hvzero] using hfourteen
        exact False.elim (actual_five_fourteen_ten_eighteen_impossible
          (t-1) K f (by omega) hf hbad)
  exact ⟨hkeep,f,K,wordPrefix (columnSum f K) 4,
    ⟨hf,hKL,hw,hcols,ho,hp,rfl,hno⟩,hcurrent⟩

theorem eleven_nine_two_vone_source
    (t L e v n : Nat) (d : Nat → Nat)
    (history : ElevenNineTwoEarlierHistory t L d e v n) (hvone : v = 1) :
    ∃ f K, SameNongrowingFourStep t L d f K
      [11,9,2,8+e+9*v] [5,9,11,8] := by
  obtain ⟨_hports,f,K,s,hstep,hcases⟩ := history
  rcases hcases with ⟨w,hs,hfourth⟩ | ⟨hvzero,_hs⟩
  · have hw8 : w = 8 := by
      rcases hfourth with ⟨hvzero,_hcases⟩ | ⟨_hvone,hw8⟩
      · omega
      · exact hw8
    rw [hs,hw8] at hstep
    exact ⟨f,K,hstep⟩
  · omega

def CorrelatedBZeroNextAncestry (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e a K b H c J, e < 2 ∧
    SameNongrowingFourStep t L d a K
      [16,13,0,9] [8,6,10,4+5*e] ∧
    SameNongrowingFourStep (t-1) K a b H
      [8,6,10,4+5*e] [4,3,5,2+2*e] ∧
    SameNongrowingFourStep ((t-1)-1) H b c J
      [4,3,5,2+2*e] [2,1,12,10+e] ∧
    ∃ f Q v n, Canonical (orbit 196 (t-4)) f Q ∧
      Q+1 = L ∧ 6 ≤ Q ∧ t-4 < t ∧ Q < L ∧
      nextWidth (columnSum f Q) Q = J ∧
      (∀ i, i < J → nextColumns (columnSum f Q) Q i = columnSum c J i) ∧
      ElevenNineTwoEarlierHistory (t-4) Q f e v n

theorem correlated_bzero_next_ancestry
    (t L : Nat) (d : Nat → Nat) (history : CorrelatedBZeroAncestry t L d) :
    CorrelatedBZeroNextAncestry t L d := by
  obtain ⟨e,a,K,b,H,c,J,he,hstep0,hstep1,hstep2,
    f,Q,v,n,hf,hQL,hQ,ht,hlt,hw,hcols,hports⟩ := history
  exact ⟨e,a,K,b,H,c,J,he,hstep0,hstep1,hstep2,
    f,Q,v,n,hf,hQL,hQ,ht,hlt,hw,hcols,
    actual_eleven_nine_two_history (t-4) Q e v n f (by omega) hf hports⟩

theorem correlated_bzero_next_preserve_history
    (t L : Nat) (d : Nat → Nat) (history : CorrelatedBZeroNextAncestry t L d) :
    CorrelatedBZeroAncestry t L d := by
  obtain ⟨e,a,K,b,H,c,J,he,hstep0,hstep1,hstep2,
    f,Q,v,n,hf,hQL,hQ,ht,hlt,hw,hcols,hnew⟩ := history
  exact ⟨e,a,K,b,H,c,J,he,hstep0,hstep1,hstep2,
    f,Q,v,n,hf,hQL,hQ,ht,hlt,hw,hcols,hnew.1⟩

theorem correlated_bzero_next_original_earlier_source
    (t L W : Nat) (h : Nat → Nat) (hWL : W+5 = L) (hW : 9 ≤ W)
    (history : CorrelatedBZeroAncestry (t-11) W h) :
    ∃ f Q e v n g K s, Canonical (orbit 196 (t-15)) f Q ∧
      ElevenNineTwoPorts (columnSum f Q) Q e v n ∧
      SameNongrowingFourStep (t-15) Q f g K [11,9,2,8+e+9*v] s ∧
      Canonical (orbit 196 (t-16)) g K ∧
      K+6 = L ∧ 8 ≤ K ∧ t-16 < t ∧ K < L ∧
      ElevenNineTwoRefinedCases e v s := by
  obtain ⟨e,_a,_A,_b,_B,_c,_C,_he,_step0,_step1,_step2,
    f,Q,v,n,hf,hQW,_hQ,_ht,_hlt,_hw,_hcols,hnew⟩ :=
    correlated_bzero_next_ancestry (t-11) W h history
  have htime : (t-11)-4 = t-15 := by omega
  rw [htime] at hf hnew
  obtain ⟨hports,g,K,s,hstep,hcases⟩ := hnew
  have hKQ : K = Q := hstep.2.1
  have hg : Canonical (orbit 196 (t-16)) g K := by
    have heq : (t-15)-1 = t-16 := by omega
    simpa only [heq] using hstep.1
  have hpositive := actual_width_four_positive (t-15) Q f (by omega) hf
  exact ⟨f,Q,e,v,n,g,K,s,hf,hports,hstep,hg,
    by omega,by omega,by omega,by omega,hcases⟩

#print axioms nine_lower_zero_upper_one_cases
#print axioms eleven_nine_two_nongrowing_cases
#print axioms five_fourteen_ten_growing_upper
#print axioms five_fourteen_ten_forward_nongrowing
#print axioms five_fourteen_ten_eighteen_nongrowing_impossible
#print axioms actual_five_fourteen_ten_eighteen_impossible
#print axioms actual_eleven_nine_two_history
#print axioms eleven_nine_two_vone_source
#print axioms correlated_bzero_next_ancestry
#print axioms correlated_bzero_next_preserve_history
#print axioms correlated_bzero_next_original_earlier_source

end Actual196TwoFourteenPZeroAOne
