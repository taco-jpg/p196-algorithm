import P196.Actual196TwoFourteenPZeroAOneNext
import P196.Actual196FourteenSourceEighteenOneGrowingContinuation

/-!
A further restriction on the SAME p=0,a=1 continuation.
The two private extraction utilities are exact compiled copies from
AOneObstruction e024e5eb. The head-one obstruction is the existing public
OneGrowingContinuation endpoint. The new result removes only a zero first
port when the newly retained p is zero; all original histories remain.
-/
namespace Actual196TwoFourteenPZeroAOne

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceEighteenOneGrowingContinuation
  (actual_one_zero_small_impossible)
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenPZeroPrehistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nongrowing_three_view
    (u v w : Nat) (s : List Nat) (h : NoOverflow [u,v,w] s 0 0) :
    ∃ A B C x y z, s = [A,B,C] ∧
      A < 19 ∧ B < 19 ∧ C < 19 ∧ x < 2 ∧ y < 2 ∧ z < 2 ∧
      SevenColumn.carry A x = 0 ∧ u = lowDigit A 0 + lowDigit A x ∧
      SevenColumn.carry B y = x ∧
      v = lowDigit B (SevenColumn.carry A 0) + lowDigit B y ∧
      SevenColumn.carry C z = y ∧
      w = lowDigit C (SevenColumn.carry B (SevenColumn.carry A 0)) +
        lowDigit C z := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨B,y,_s2,hs1,hB,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨C,z,_s3,hs2,hC,hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  cases tail2
  exact ⟨A,B,C,x,y,z,by rw [hs0,hs1,hs2],hA,hB,hC,hx,hy,hz,
    hy0,hv0,hy1,hv1,hy2,hv2⟩

private theorem actual_nongrowing_three
    (t L u v w A B C : Nat) (d : Nat → Nat)
    (hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [u,v,w])
    (hmode : ∀ q K, Admissible K q → 3 ≤ K →
      wordPrefix (nextColumns q K) 3 = [u,v,w] →
      DecimalDigits.carry q K = 0)
    (hsource : ∀ s, NoOverflow [u,v,w] s 0 0 → s = [A,B,C]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 3 = [A,B,C] := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := hmode q K ha hK hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [u,v,w] ha hK ho hip
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,hsource _ hno⟩

theorem sixteen_four_small_nongrowing_source
    (b l : Nat) (hb : b < 2) (_hl : l < 2) (horder : b = 0 → l = 0)
    (s : List Nat) (h : NoOverflow [16,4,2*b+9*l] s 0 0) :
    s = [8,2,b+4*l] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view 16 4 (2*b+9*l) s h
  have hstage0 : A = 8 ∧ x = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  obtain ⟨rfl,rfl⟩ := hstage0
  change SevenColumn.carry B y = 0 at hy1
  change 4 = lowDigit B 0 + lowDigit B y at hv1
  have hstage1 : B = 2 ∧ y = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  obtain ⟨rfl,rfl⟩ := hstage1
  change SevenColumn.carry C z = 0 at hy2
  change 2*b+9*l = lowDigit C 0 + lowDigit C z at hv2
  have hC10 : C < 10 := by
    simp only [SevenColumn.carry] at hy2
    omega
  have hCz10 : C+z < 10 := by
    simp only [SevenColumn.carry] at hy2
    omega
  have hvalue : 2*b+9*l = C+(C+z) := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,Nat.mod_eq_of_lt hC10,
      Nat.mod_eq_of_lt hCz10] using hv2
  have hCform : C = b+4*l := by
    have hbb : b = 0 ∨ b = 1 := by omega
    rcases hbb with hb0 | hb1
    · have hl0 := horder hb0
      omega
    · rw [hb1] at hvalue
      omega
  simpa only [hCform] using hs

theorem eight_two_small_nongrowing_source
    (b l : Nat) (hb : b < 2) (_hl : l < 2)
    (s : List Nat) (h : NoOverflow [8,2,b+4*l] s 0 0) :
    s = [4,1,2*l] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view 8 2 (b+4*l) s h
  have hstage0 : A = 4 ∧ x = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  obtain ⟨rfl,rfl⟩ := hstage0
  change SevenColumn.carry B y = 0 at hy1
  change 2 = lowDigit B 0 + lowDigit B y at hv1
  have hstage1 : B = 1 ∧ y = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  obtain ⟨rfl,rfl⟩ := hstage1
  change SevenColumn.carry C z = 0 at hy2
  change b+4*l = lowDigit C 0 + lowDigit C z at hv2
  have hCform : C = 2*l := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  simpa only [hCform] using hs

theorem four_one_even_nongrowing_source
    (l : Nat) (hl : l < 2) (s : List Nat)
    (h : NoOverflow [4,1,2*l] s 0 0) :
    s = [2,0,10+l] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view 4 1 (2*l) s h
  have hstage0 : A = 2 ∧ x = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  obtain ⟨rfl,rfl⟩ := hstage0
  change SevenColumn.carry B y = 0 at hy1
  change 1 = lowDigit B 0 + lowDigit B y at hv1
  have hstage1 : B = 0 ∧ y = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  obtain ⟨rfl,rfl⟩ := hstage1
  change SevenColumn.carry C z = 1 at hy2
  change 2*l = lowDigit C 0 + lowDigit C z at hv2
  have hCform : C = 10+l := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  simpa only [hCform] using hs

theorem two_zero_ten_bit_nongrowing_source
    (l : Nat) (hl : l < 2) (s : List Nat)
    (h : NoOverflow [2,0,10+l] s 0 0) :
    s = [1,0,5] := by
  obtain ⟨A,B,C,x,y,z,hs,hA,hB,hC,hx,hy,hz,hy0,hv0,hy1,hv1,hy2,hv2⟩ :=
    nongrowing_three_view 2 0 (10+l) s h
  have hstage0 : A = 1 ∧ x = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 hv0
    omega
  obtain ⟨rfl,rfl⟩ := hstage0
  change SevenColumn.carry B y = 0 at hy1
  change 0 = lowDigit B 0 + lowDigit B y at hv1
  have hstage1 : B = 0 ∧ y = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  obtain ⟨rfl,rfl⟩ := hstage1
  change SevenColumn.carry C z = 0 at hy2
  change 10+l = lowDigit C 0 + lowDigit C z at hv2
  have hCform : C = 5 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  simpa only [hCform] using hs

theorem actual_four_one_even_impossible
    (t L l : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hl : l < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [4,1,2*l]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hc,_ho,heprefix⟩ :=
    actual_nongrowing_three t L 4 1 (2*l) 2 0 (10+l) d (by omega) hd hp
      (small_second_three_mode 4 1 (2*l) (by decide) (by decide) (by decide))
      (four_one_even_nongrowing_source l hl)
  obtain ⟨f,H,hf,hHK,_hw2,_hc2,_ho2,hfprefix⟩ :=
    actual_nongrowing_three (t-1) K 2 0 (10+l) 1 0 5 e (by omega) he heprefix
      (small_second_three_mode 2 0 (10+l) (by decide) (by decide) (by decide))
      (two_zero_ten_bit_nongrowing_source l hl)
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hfprefix
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hfprefix
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hfprefix
  change columnSum f H 0 = 1 at h0
  change columnSum f H 1 = 0 at h1
  change columnSum f H 2 = 5 at h2
  have hfour : wordPrefix (columnSum f H) 4 = [1,0,5,columnSum f H 3] := by
    rw [prefix_four,h0,h1,h2]
  exact actual_one_zero_small_impossible ((t-1)-1) H 5 (columnSum f H 3)
    f (by omega) (by decide) hf hfour

theorem actual_sixteen_four_small_impossible
    (t L b l w : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hb : b < 2) (hl : l < 2) (horder : b = 0 → l = 0)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,4,2*b+9*l,w]) : False := by
  have hthree : wordPrefix (columnSum d L) 3 = [16,4,2*b+9*l] := by
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
    have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
    have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
    change columnSum d L 0 = 16 at h0
    change columnSum d L 1 = 4 at h1
    change columnSum d L 2 = 2*b+9*l at h2
    rw [prefix_three,h0,h1,h2]
  have hmode : ∀ q K, Admissible K q → 3 ≤ K →
      wordPrefix (nextColumns q K) 3 = [16,4,2*b+9*l] →
      DecimalDigits.carry q K = 0 := by
    intro q K hq _hK hprefix
    have hhead := congrArg (fun s : List Nat => s.headD 0) hprefix
    change nextColumns q K 0 = 16 at hhead
    exact forward_head_gt_ten_nongrowing q K hq (by omega)
  obtain ⟨e,K,he,hKL,_hw,_hc,_ho,heprefix⟩ :=
    actual_nongrowing_three t L 16 4 (2*b+9*l) 8 2 (b+4*l) d
      (by omega) hd hthree hmode (sixteen_four_small_nongrowing_source b l hb hl horder)
  obtain ⟨f,H,hf,hHK,_hw2,_hc2,_ho2,hfprefix⟩ :=
    actual_nongrowing_three (t-1) K 8 2 (b+4*l) 4 1 (2*l) e (by omega) he heprefix
      (small_second_three_mode 8 2 (b+4*l) (by decide) (by decide) (by decide))
      (eight_two_small_nongrowing_source b l hb hl)
  exact actual_four_one_even_impossible ((t-1)-1) H l f (by omega) hl hf hfprefix

theorem actual_sixteen_aone_first_bit_one
    (t L a b l w : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (ha : a < 2) (hb : b < 2) (hl : l < 2) (horder : b = 0 → l ≤ a)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,4+9*a,2*b+9*l,w]) :
    a = 1 := by
  by_cases ha1 : a = 1
  · exact ha1
  · have ha0 : a = 0 := by omega
    have hbound : b = 0 → l = 0 := by
      intro hb0
      have hh := horder hb0
      omega
    have hprefix : wordPrefix (columnSum d L) 4 = [16,4,2*b+9*l,w] := by
      simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hp
    exact False.elim (actual_sixteen_four_small_impossible t L b l w d hL
      hb hl hbound hd hprefix)

theorem actual_pzero_next_first_bit_one
    (t K p z b j a l m n x w : Nat) (d : Nat → Nat)
    (hK : 5 ≤ K) (hz : z < 2) (hb : b < 2) (hp0 : p = 0)
    (hpj : p = 0 → j = 1)
    (hd : Canonical (orbit 196 t) d K)
    (hports : SixteenAOneNextPorts (columnSum d K) K p z b j a l m n x w) :
    a = 1 := by
  obtain ⟨ha,hl,_hm,_hn,_hw,_ho,_hc1,_hc2,_hc3,_hr1,_hr2,_hr3,_hr4,
    hprefix,_hy2,_hy3,_hv3,horder⟩ := hports
  have hj1 := hpj hp0
  have hthird : AOneNGThird p z b j = 4+2*b := by
    simp only [AOneNGThird,hp0,hj1]
    omega
  have hprefix' : wordPrefix (columnSum d K) 4 = [16,4+9*a,2*b+9*l,w] := by
    rw [hthird,hp0] at hprefix
    simpa only [Nat.mul_zero,Nat.add_zero,Nat.add_sub_cancel_left] using hprefix
  have hbound : b = 0 → l ≤ a := by
    intro hb0
    apply horder
    omega
  exact actual_sixteen_aone_first_bit_one t K a b l w d hK ha hb hl hbound hd hprefix'

#print axioms sixteen_four_small_nongrowing_source
#print axioms eight_two_small_nongrowing_source
#print axioms four_one_even_nongrowing_source
#print axioms two_zero_ten_bit_nongrowing_source
#print axioms actual_four_one_even_impossible
#print axioms actual_sixteen_four_small_impossible
#print axioms actual_sixteen_aone_first_bit_one
#print axioms actual_pzero_next_first_bit_one

end Actual196TwoFourteenPZeroAOne
