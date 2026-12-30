import P196.Actual196TwoFourteenPZeroAOneCorrelation

/-!
Actual ancestry of the SAME correlated b=0 row [16,13,0,9].
The original PZeroActualSource witnesses and every old branch remain intact.
The first nongrowing inverse retains both emitted-nine alternatives. The final
growing source retains actual forward and reverse carry witnesses.

The private growing_small_second_view below is an exact attributed copy from
Actual196FourteenSourceEighteenOneGrowingModes, source
c5e79eb374a091924f46605ceb7ed2470cae8850. This avoids an unrelated import.
All other inherited results are used through their existing public interfaces.
-/
namespace Actual196TwoFourteenPZeroAOne

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196TwoFourteenOuterDescent

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_small_second_view
    (u v w : Nat) (hu : u = 0 ∨ u = 1) (s : List Nat)
    (h : OverflowTail [u,v,w] s (10+u) 1 1) :
    ∃ B C r n, s = [9,B,C] ∧ B < 19 ∧ C < 19 ∧ r < 2 ∧ n < 2 ∧
      (B+r)/10 = 0 ∧ v = (B+1)%10+9 ∧
      w = (C+(B+1)/10)%10+(B+r)%10 ∧ (C+n)/10 = r := by
  obtain ⟨A,p,_s1,hs0,hA,hp,_hy0,hv0,tail0⟩ := overflow_uncons h
  have hfirst : A = 9 ∧ p = 0 := by
    simp only [SevenColumn.lowDigit] at hv0
    rcases hu with hu | hu <;> omega
  obtain ⟨rfl,rfl⟩ := hfirst
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  have hq0 : q = 0 := by
    simp only [SevenColumn.carry] at hy1
    omega
  rcases hq0 with rfl
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨n,hn,hy3⟩ := tail2.outer_carry
  cases tail2
  refine ⟨B,C,r,n,by rw [hs0,hs1,hs2],hB,hC,hr,hn,?_,?_,?_,?_⟩
  · exact hy2
  · simpa [SevenColumn.carry,SevenColumn.lowDigit] using hv1
  · simpa [SevenColumn.carry,SevenColumn.lowDigit] using hv2
  · exact hy3

theorem sixteen_thirteen_zero_nongrowing_cases
    (s : List Nat) (h : NoOverflow [16,13,0,9] s 0 0) :
    ∃ e, e < 2 ∧ s = [8,6,10,4+5*e] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 16 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A = 8 := by simpa using heq0
  have hp0 : p = 0 := by simpa using hport0
  rw [hlow0,hp0] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 13 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have h1 : B = 6 := by simpa using heq1
  have hq1 : q = 1 := by simpa using hport1
  rw [hlow1,hq1] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have hCdiv := Nat.mod_add_div C 10
  have hCrdiv := Nat.mod_add_div (C+r) 10
  have hc : C = 10 ∧ r = 0 := by
    change (C+r)/10 = 1 at hy2
    change 0 = C%10+(C+r)%10 at hv2
    omega
  obtain ⟨h2,hr0⟩ := hc
  rw [h2,hr0] at tail2
  obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hDn := Nat.mod_add_div (D+n) 10
  have hDlow := Nat.mod_add_div (D+1) 10
  have hcases : D = 4 ∨ D = 9 := by
    change (D+n)/10 = 0 at hy3
    change 9 = (D+1)%10+(D+n)%10 at hv3
    omega
  cases tail3
  rcases hcases with h4 | h9
  · refine ⟨0,by decide,?_⟩
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h4]
  · refine ⟨1,by decide,?_⟩
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h9]

theorem eight_six_ten_nongrowing_shape
    (e : Nat) (he : e < 2) (s : List Nat)
    (h : NoOverflow [8,6,10,4+5*e] s 0 0) :
    s = [4,3,5,2+2*e] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 8 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A = 4 := by simpa using heq0
  have hp0 : p = 0 := by simpa using hport0
  rw [hlow0,hp0] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 6 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have h1 : B = 3 := by simpa using heq1
  have hq0 : q = 0 := by simpa using hport1
  rw [hlow1,hq0] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 10 C 0 0 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
  have h2 : C = 5 := by simpa using heq2
  have hr0 : r = 0 := by simpa using hport2
  rw [hlow2,hr0] at tail2
  obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have hDn := Nat.mod_add_div (D+n) 10
  have hDlow := Nat.mod_add_div D 10
  have h3 : D = 2+2*e := by
    change (D+n)/10 = 0 at hy3
    change 4+5*e = D%10+(D+n)%10 at hv3
    have hecases : e = 0 ∨ e = 1 := by omega
    rcases hecases with he0 | he1 <;> omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem four_three_five_nongrowing_shape
    (e : Nat) (he : e < 2) (s : List Nat)
    (h : NoOverflow [4,3,5,2+2*e] s 0 0) :
    s = [2,1,12,10+e] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A = 2 := by simpa using heq0
  have hp0 : p = 0 := by simpa using hport0
  rw [hlow0,hp0] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 3 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have h1 : B = 1 := by simpa using heq1
  have hq1 : q = 1 := by simpa using hport1
  rw [hlow1,hq1] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 5 C 0 1 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
  have h2 : C = 12 := by simpa using heq2
  have hr1 : r = 1 := by simpa using hport2
  rw [hlow2,hr1] at tail2
  obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique (2+2*e) D 1 1 n
    (by omega) (by omega) (by omega) hD (by decide) hn hy3 hv3
  have h3 : D = 10+e := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem two_one_twelve_nongrowing_shape
    (e : Nat) (he : e < 2) (s : List Nat)
    (h : NoOverflow [2,1,12,10+e] s 0 0) :
    s = [1,0,16,4+e] := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have h0 : A = 1 := by simpa using heq0
  have hp0 : p = 0 := by simpa using hport0
  rw [hlow0,hp0] at tail0
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 1 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have h1 : B = 0 := by simpa using heq1
  have hq1 : q = 1 := by simpa using hport1
  rw [hlow1,hq1] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 12 C 0 1 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 hv2
  have h2 : C = 16 := by simpa using heq2
  have hr0 : r = 0 := by simpa using hport2
  rw [hlow2,hr0] at tail2
  obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique (10+e) D 1 0 n
    (by omega) (by omega) (by omega) hD (by decide) hn hy3 hv3
  have h3 : D = 4+e := by omega
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem one_zero_sixteen_growing_lower
    (w : Nat) (s : List Nat) (h : OverflowTail [0,16,w] s 10 1 1) :
    6 ≤ w := by
  obtain ⟨B,C,r,n,_hs,hB,_hC,hr,_hn,hy,hv,hw,_hyn⟩ :=
    growing_small_second_view 0 16 w (Or.inl rfl) s h
  have hB6 : B = 6 := by omega
  rw [hB6] at hw
  change w = C%10+(6+r)%10 at hw
  have hsmall : 6+r < 10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at hw
  omega

theorem actual_one_zero_sixteen_lower
    (t L w : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,0,16,w]) :
    6 ≤ w := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun s : List Nat => s.getD 0 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hw,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hw
  have hip := (image_four (columnSum e K) K L d (by omega) hcols).trans hp
  obtain ⟨_hzero,htail⟩ := growing_four_frame 1 0 16 w
    (by decide) (by decide) (columnSum e K) K
    (canonical_admissible _ _ _ he) (by omega) ho hip
  exact one_zero_sixteen_growing_lower w _ htail

private theorem mode_sixteen_thirteen_zero
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (_hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [16,13,0,9]) :
    DecimalDigits.carry q K = 0 := by
  have hhead := congrArg (fun s : List Nat => s.getD 0 0) hp
  change nextColumns q K 0 = 16 at hhead
  exact forward_head_gt_ten_nongrowing q K ha (by omega)

private theorem mode_eight_six_ten
    (e : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [8,6,10,4+5*e]) :
    DecimalDigits.carry q K = 0 := by
  apply short_forward_nongrowing 8 [6,10,4+5*e] (by decide) (by decide)
    (q := q) (K := K) (ha := ha) (hK := by change 4 ≤ K; exact hK) (hp := hp)
  intro s h
  obtain ⟨A,p,_s1,_hs,_hA,hp,_hy,hv,_tail⟩ := overflow_uncons h
  simp only [SevenColumn.lowDigit] at hv
  omega

private theorem mode_four_three_five
    (e : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [4,3,5,2+2*e]) :
    DecimalDigits.carry q K = 0 := by
  apply short_forward_nongrowing 4 [3,5,2+2*e] (by decide) (by decide)
    (q := q) (K := K) (ha := ha) (hK := by change 4 ≤ K; exact hK) (hp := hp)
  intro s h
  obtain ⟨A,p,_s1,_hs,hA,hp,_hy,hv,tail⟩ := overflow_uncons h
  have hfirst : A = 9 ∧ p = 0 := by
    simp only [SevenColumn.lowDigit] at hv
    omega
  obtain ⟨hA9,hp0⟩ := hfirst
  rw [hA9,hp0] at tail
  obtain ⟨B,r,_s2,_hs2,_hB,hr,hy2,hv2,_tail2⟩ := overflow_uncons tail
  have hr0 : r = 0 := by
    change (9+r)/10 = 0 at hy2
    omega
  rw [hr0] at hv2
  change 5 = (B+1)%10+9 at hv2
  omega

theorem actual_two_one_twelve_growing_predecessor
    (t L e : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hebit : e < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,1,12,10+e]) :
    ∃ f K, Canonical (orbit 196 (t-1)) f K ∧ K+1 = L ∧
      nextWidth (columnSum f K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum f K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum f K) K = 1 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨f,K,hf,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  have ha := canonical_admissible _ _ _ hf
  have hmax : nextWidth (columnSum f K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four (columnSum f K) K L d (by omega) hcols).trans hp
  have ho : DecimalDigits.carry (columnSum f K) K = 1 := by
    by_cases hzero : DecimalDigits.carry (columnSum f K) K = 0
    · have hKL : K = L := by simpa [nextWidth,hzero] using hw
      have hno := nongrowing_prefix (columnSum f K) K 4 [2,1,12,10+e]
        ha hK hzero hip
      have hsource := two_one_twelve_nongrowing_shape e hebit _ hno
      have hbound := actual_one_zero_sixteen_lower (t-1) K (4+e) f
        (by omega) hf hsource
      omega
    · have hbound := DecimalDigits.carry_bounded (columnSum f K) K
        ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hw
  exact ⟨f,K,hf,hKL,hw,hcols,ho⟩

def ElevenNineTwoPorts (q : Nat → Nat) (K e v n : Nat) : Prop :=
  e < 2 ∧ v < 2 ∧ n < 2 ∧
    DecimalDigits.carry q K = 1 ∧
    DecimalDigits.carry q 1 = 1 ∧
    DecimalDigits.carry q 2 = 1 ∧
    DecimalDigits.carry q 3 = 0 ∧
    DecimalDigits.carry q 4 = v ∧
    DecimalDigits.carry q (K-1) = 0 ∧
    DecimalDigits.carry q (K-2) = 0 ∧
    DecimalDigits.carry q (K-3) = v ∧
    DecimalDigits.carry q (K-4) = n ∧
    wordPrefix q 4 = [11,9,2,8+e+9*v] ∧
    SevenColumn.carry (8+e+9*v) n = v ∧
    (e = 1 → v = 0 → n = 0)

theorem two_one_twelve_growing_ports
    (K e : Nat) (q : Nat → Nat) (hK : 4 ≤ K) (hebit : e < 2)
    (ha : Admissible K q) (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [2,1,12,10+e]) :
    ∃ v n, ElevenNineTwoPorts q K e v n := by
  let v := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  have hv : v < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
    dsimp [v]
    omega
  have hn : n < 2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    dsimp [n]
    omega
  obtain ⟨hq0,htail⟩ := growing_four_frame 2 1 12 (10+e)
    (by decide) (by decide) q K ha hK ho hp
  change q 0 = 11 at hq0
  obtain ⟨B,C,r,n0,hs,hB,_hC,hr,_hn0,hy,hsecond,_hfourth,_hyend⟩ :=
    growing_small_second_view 1 12 (10+e) (Or.inr rfl) _ htail
  have hB2 : B = 2 := by omega
  have hq1 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have hq2 := congrArg (fun s : List Nat => s.getD 1 0) hs
  change q 1 = 9 at hq1
  change q 2 = B at hq2
  rw [hB2] at hq2
  have hc1 : DecimalDigits.carry q 1 = 1 := by
    change (q 0+0)/10 = 1
    rw [hq0]
  have hc2 : DecimalDigits.carry q 2 = 1 := by
    change (q 1+DecimalDigits.carry q 1)/10 = 1
    rw [hq1,hc1]
  have hc3 : DecimalDigits.carry q 3 = 0 := by
    change (q 2+DecimalDigits.carry q 2)/10 = 0
    rw [hq2,hc2]
  have hrev2 := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [show K-1-2 = K-3 by omega,hq2] at hrev2
  change DecimalDigits.carry q (K-2) = (2+v)/10 at hrev2
  have hvsmall : 2+v < 10 := by omega
  rw [Nat.div_eq_of_lt hvsmall] at hrev2
  have hrev1 := (folded_carry_transition q K 1 (by omega) ha.2.2.2.1).2
  rw [show K-1-1 = K-2 by omega,hq1,hrev2] at hrev1
  change DecimalDigits.carry q (K-1) = 0 at hrev1
  have hrev3 := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [show K-1-3 = K-4 by omega] at hrev3
  have hy3 : SevenColumn.carry (q 3) n = v := hrev3.symm
  have hdelay := folded_delay_update q K 2 (by omega) ha.2.2.2.1
  rw [show 2+1 = 3 by decide,show K-1-2 = K-3 by omega,hq2] at hdelay
  have hout3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 3 = 10+e at hout3
  have hemit := folded_emission_overflow q K 3 (by omega) ho
  rw [hout3,hc3,hdelay] at hemit
  have hsmall : 2+v < 10 := by omega
  change 10+e = (q 3)%10+(2+v)%10 at hemit
  rw [Nat.mod_eq_of_lt hsmall] at hemit
  have hw19 : q 3 < 19 := by
    have h := ha.2.2.1 3 (by omega)
    omega
  have hq3 : q 3 = 8+e+9*v := by
    have hyc := hy3
    change (q 3+n)/10 = v at hyc
    have hcases : v = 0 ∨ v = 1 := by omega
    rcases hcases with hv0 | hv1
    · have hlt : q 3 < 10 := by omega
      rw [Nat.mod_eq_of_lt hlt,hv0] at hemit
      omega
    · by_cases hlt : q 3 < 10
      · have hq9 : q 3 = 9 := by omega
        rw [hq9,hv1] at hemit
        omega
      · have hmod : (q 3)%10 = q 3-10 := by omega
        rw [hmod,hv1] at hemit
        omega
  have hc4 : DecimalDigits.carry q 4 = v := by
    change (q 3+DecimalDigits.carry q 3)/10 = v
    rw [hq3,hc3]
    omega
  have hyn : SevenColumn.carry (8+e+9*v) n = v := by
    rw [←hq3]
    exact hy3
  have hboundary : e = 1 → v = 0 → n = 0 := by
    intro he1 hv0
    have h := hyn
    rw [he1,hv0] at h
    change (9+n)/10 = 0 at h
    omega
  refine ⟨v,n,hebit,hv,hn,ho,hc1,hc2,hc3,hc4,hrev1,hrev2,rfl,rfl,?_,hyn,hboundary⟩
  rw [prefix_four,hq0,hq1,hq2,hq3]

theorem correlated_bzero_width_nine
    (q : Nat → Nat) (K : Nat) (hK : 7 ≤ K)
    (hthree : q 3 = 9)
    (hlow : DecimalDigits.carry q 3 = 0)
    (hreverse : DecimalDigits.carry q (K-4) = 1) :
    9 ≤ K := by
  by_cases hwide : 9 ≤ K
  · exact hwide
  · have hcases : K = 7 ∨ K = 8 := by omega
    rcases hcases with h7 | h8
    · rw [h7] at hreverse
      change DecimalDigits.carry q 3 = 1 at hreverse
      omega
    · rw [h8] at hreverse
      change DecimalDigits.carry q 4 = 1 at hreverse
      change (q 3+DecimalDigits.carry q 3)/10 = 1 at hreverse
      rw [hthree,hlow] at hreverse
      contradiction

def CorrelatedBZeroAncestry (t L : Nat) (d : Nat → Nat) : Prop :=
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
      ElevenNineTwoPorts (columnSum f Q) Q e v n

theorem actual_correlated_bzero_ancestry
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,13,0,9]) :
    CorrelatedBZeroAncestry t L d := by
  obtain ⟨a,K,ha,hKL,hw0,hcols0,ho0,hno0⟩ :=
    actual_nongrowing_four_relation t L 16 13 0 9 d (by omega)
      hd hp mode_sixteen_thirteen_zero
  obtain ⟨e,hebit,hpa⟩ := sixteen_thirteen_zero_nongrowing_cases _ hno0
  obtain ⟨b,H,hb,hHK,hw1,hcols1,ho1,hno1⟩ :=
    actual_nongrowing_four_relation (t-1) K 8 6 10 (4+5*e) a (by omega)
      ha hpa (mode_eight_six_ten e)
  have hpb := eight_six_ten_nongrowing_shape e hebit _ hno1
  obtain ⟨c,J,hc,hJH,hw2,hcols2,ho2,hno2⟩ :=
    actual_nongrowing_four_relation ((t-1)-1) H 4 3 5 (2+2*e) b (by omega)
      hb hpb (mode_four_three_five e)
  have hpc := four_three_five_nongrowing_shape e hebit _ hno2
  obtain ⟨f,Q,hf,hQJ,hw3,hcols3,ho3⟩ :=
    actual_two_one_twelve_growing_predecessor (((t-1)-1)-1) J e c
      (by omega) hebit hc hpc
  have hQ : 4 ≤ Q := by omega
  have hip := (image_four (columnSum f Q) Q J c (by omega) hcols3).trans hpc
  obtain ⟨v,n,hports⟩ := two_one_twelve_growing_ports Q e
    (columnSum f Q) hQ hebit (canonical_admissible _ _ _ hf) ho3 hip
  have htime : (((t-1)-1)-1)-1 = t-4 := by omega
  rw [htime] at hf
  have hpositive := actual_width_four_positive (((t-1)-1)-1) J c (by omega) hc
  refine ⟨e,a,K,b,H,c,J,hebit,?_,?_,?_,f,Q,v,n,hf,?_,?_,?_,?_,hw3,hcols3,hports⟩
  · exact ⟨ha,hKL,hw0,hcols0,ho0,hp,hpa,hno0⟩
  · exact ⟨hb,hHK,hw1,hcols1,ho1,hpa,hpb,hno1⟩
  · exact ⟨hc,hJH,hw2,hcols2,ho2,hpb,hpc,hno2⟩
  all_goals omega

theorem correlated_bzero_earlier_source
    (t L : Nat) (d : Nat → Nat) (history : CorrelatedBZeroAncestry t L d) :
    ∃ f Q e v n, Canonical (orbit 196 (t-4)) f Q ∧
      Q+1 = L ∧ 6 ≤ Q ∧ t-4 < t ∧ Q < L ∧
      ElevenNineTwoPorts (columnSum f Q) Q e v n := by
  obtain ⟨e,_a,_K,_b,_H,_c,_J,_he,_step0,_step1,_step2,
    f,Q,v,n,hf,hQL,hQ,ht,hlt,_hw,_hcols,hports⟩ := history
  exact ⟨f,Q,e,v,n,hf,hQL,hQ,ht,hlt,hports⟩

def PZeroAOneBZeroHistory
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat) : Prop :=
  PZeroActualSource t L J7 z r 1 b c n7 e7 ∧
    ∃ e K f Q p j k n0,
      SameNongrowingFourStep (t-7) J7 e7 e K
        [12,16,4+2*z+9*b,2+3*z+2*r+9*c]
        [6,8,2+z+4*b,10*b+(2+3*z+2*r+9*c)/2] ∧
      Canonical (orbit 196 (t-9)) f Q ∧ Q+1 = K ∧ 5 ≤ Q ∧ Q+4 = L ∧
      nextWidth (columnSum f Q) Q = K ∧
      (∀ i, i < K → nextColumns (columnSum f Q) Q i = columnSum e K i) ∧
      AOneGrowingPorts (columnSum f Q) Q z r b c p j k n0 ∧
      ∃ g H x, SameNongrowingFourStep (t-9) Q f g H
        [15,2+9*p,z+4*b+9*j,(10*b+(2+3*z+2*r+9*c)/2-(z+4*b))+9*k]
        [7,11+4*p,AOneNGThird p z b j,x] ∧
      ∃ h W a l m n w, Canonical (orbit 196 (t-11)) h W ∧
        W+1 = H ∧ W+5 = L ∧ 5 ≤ W ∧ t-11 < t ∧ W < L ∧
        nextWidth (columnSum h W) W = H ∧
        (∀ i, i < H → nextColumns (columnSum h W) W i = columnSum g H i) ∧
        SixteenAOneNextPorts (columnSum h W) W p z b j a l m n x w ∧
        (p = 0 → j = 1) ∧ (p = 0 → 0 < z+4*b) ∧
        (p = 0 → a = 1 ∧ z+b = 1 ∧
          (b = 0 → r = 0 ∧ c = 0 ∧ k = 0 ∧ l = 0 ∧ m = 1 ∧ n = 1 ∧
            w = 9 ∧ x = 10 ∧
            wordPrefix (columnSum h W) 4 = [16,13,0,9] ∧ 7 ≤ W)) ∧
        (p = 0 → b = 0 → 9 ≤ W ∧ CorrelatedBZeroAncestry (t-11) W h)

theorem pzero_aone_bzero_history
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (history : PZeroAOneCorrelatedHistory t L J7 z r b c n7 e7) :
    PZeroAOneBZeroHistory t L J7 z r b c n7 e7 := by
  obtain ⟨keep,e,K,f,Q,p,j,k,n0,hng,hf,hQK,hQ,hQL,hw,hcols,hports,
    g,H,x,hng2,h,W,a,l,m,n,w,hh,hWH,hWL,hW,ht,hWLt,
    hw2,hcols2,hnext,hpj,hpositive,hcorr⟩ := history
  have hnew : p = 0 → b = 0 → 9 ≤ W ∧ CorrelatedBZeroAncestry (t-11) W h := by
    intro hp0 hb0
    obtain ⟨_ha1,_hsum,hcase⟩ := hcorr hp0
    obtain ⟨_hr0,_hc0,_hk0,hl0,_hm1,hn1,_hw9,_hx10,hprefix,hW7⟩ := hcase hb0
    obtain ⟨_ha,_hl,_hm,_hn,_hw,_ho,_hc1,_hc2,hc3,_hr1,_hr2,_hr3,hr4,
      _hprefix,_hy2,_hy3,_hx,_horder⟩ := hnext
    rw [hl0] at hc3
    rw [hn1] at hr4
    have hthree := congrArg (fun s : List Nat => s.getD 3 0) hprefix
    change columnSum h W 3 = 9 at hthree
    have hW9 := correlated_bzero_width_nine (columnSum h W) W hW7 hthree hc3 hr4
    exact ⟨hW9,actual_correlated_bzero_ancestry (t-11) W h (by omega) hh hprefix⟩
  exact ⟨keep,e,K,f,Q,p,j,k,n0,hng,hf,hQK,hQ,hQL,hw,hcols,hports,
    g,H,x,hng2,h,W,a,l,m,n,w,hh,hWH,hWL,hW,ht,hWLt,
    hw2,hcols2,hnext,hpj,hpositive,hcorr,hnew⟩

theorem pzero_aone_bzero_preserve_history
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (history : PZeroAOneBZeroHistory t L J7 z r b c n7 e7) :
    PZeroAOneCorrelatedHistory t L J7 z r b c n7 e7 := by
  obtain ⟨keep,e,K,f,Q,p,j,k,n0,hng,hf,hQK,hQ,hQL,hw,hcols,hports,
    g,H,x,hng2,h,W,a,l,m,n,w,hh,hWH,hWL,hW,ht,hWLt,
    hw2,hcols2,hnext,hpj,hpositive,hcorr,_hnew⟩ := history
  exact ⟨keep,e,K,f,Q,p,j,k,n0,hng,hf,hQK,hQ,hQL,hw,hcols,hports,
    g,H,x,hng2,h,W,a,l,m,n,w,hh,hWH,hWL,hW,ht,hWLt,
    hw2,hcols2,hnext,hpj,hpositive,hcorr⟩

theorem correlated_bzero_original_earlier_source
    (t L W : Nat) (h : Nat → Nat) (hWL : W+5 = L) (hW : 9 ≤ W)
    (history : CorrelatedBZeroAncestry (t-11) W h) :
    ∃ f Q e v n, Canonical (orbit 196 (t-15)) f Q ∧
      Q+6 = L ∧ 8 ≤ Q ∧ t-15 < t ∧ Q < L ∧
      ElevenNineTwoPorts (columnSum f Q) Q e v n := by
  obtain ⟨f,Q,e,v,n,hf,hQW,_hQ,ht,_hlt,hports⟩ :=
    correlated_bzero_earlier_source (t-11) W h history
  have htime : (t-11)-4 = t-15 := by omega
  rw [htime] at hf
  exact ⟨f,Q,e,v,n,hf,by omega,by omega,by omega,by omega,hports⟩

#print axioms sixteen_thirteen_zero_nongrowing_cases
#print axioms eight_six_ten_nongrowing_shape
#print axioms four_three_five_nongrowing_shape
#print axioms two_one_twelve_nongrowing_shape
#print axioms one_zero_sixteen_growing_lower
#print axioms actual_one_zero_sixteen_lower
#print axioms actual_two_one_twelve_growing_predecessor
#print axioms two_one_twelve_growing_ports
#print axioms correlated_bzero_width_nine
#print axioms actual_correlated_bzero_ancestry
#print axioms correlated_bzero_earlier_source
#print axioms pzero_aone_bzero_history
#print axioms pzero_aone_bzero_preserve_history
#print axioms correlated_bzero_original_earlier_source

end Actual196TwoFourteenPZeroAOne
