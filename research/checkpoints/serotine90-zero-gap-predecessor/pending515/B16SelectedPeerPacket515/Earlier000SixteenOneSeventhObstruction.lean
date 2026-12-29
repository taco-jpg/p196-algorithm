import P196.Direct196Nongrowth.Earlier000SixteenOneSixth
import P196.Direct196Nongrowth.Earlier000OlderZeroThetaEpsilonOneFixedFifth

/-! SOURCE_ONLY_UNCOMPILED checkpoint.
Exact seventh-column obstruction for the SAME B16 epsilon-one history.
The accepted actual seven-high growing predecessor supplies the older bound. -/
namespace P196.Direct196Nongrowth.Earlier000SixteenOneSeventhObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail lowDigit)
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FourteenSourceNineReturnSlice (overflow_uncons growing_four_frame)
open Actual196FourteenSourceEighteenOneGrowing
open P196.Direct196Nongrowth.Earlier000SixteenOneSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private theorem bit_cases (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by omega

private theorem active_seven (L i : Nat) (hL : 7 ≤ L) (hi : i ≤ 6) :
    i < L := by omega

private theorem bounded_zero_residue (x : Nat)
    (hx : x ≤ 18) (h : (x + 1) % 10 = 0) : x = 9 := by
  have hDivision := Nat.mod_add_div (x + 1) 10
  have hQuotient : (x + 1) / 10 = 1 := by omega
  omega

private theorem five_boundary (x r z : Nat)
    (hx : x ≤ 18) (hr : r ≤ 1) (hz : z ≤ 1)
    (h : 5 = (x + r) % 10 + (6 + 9 * r + z) % 10) :
    r = 1 ∧ x = 9 ∧ z = 0 := by
  have hrOne : r = 1 := by
    rcases bit_cases r hr with hZero | hOne
    · rcases bit_cases z hz with rfl | rfl <;>
        simp only [hZero, Nat.mul_zero, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] at h <;> omega
    · exact hOne
  have hzZero : z = 0 := by
    rcases bit_cases z hz with hZero | hOne
    · exact hZero
    · simp only [hrOne, hOne, Nat.mul_one, Nat.reduceAdd, Nat.reduceMod] at h
      omega
  have hResidue : (x + 1) % 10 = 0 := by
    simp only [hrOne, hzZero, Nat.mul_one, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] at h
    omega
  exact ⟨hrOne, bounded_zero_residue x hx hResidue, hzZero⟩

private theorem nine_boundary (x z : Nat)
    (hx : x ≤ 18) (hz : z ≤ 1)
    (hReverse : 0 = (9 + z) / 10)
    (h : 9 = (x + 1) % 10 + (9 + z) % 10) :
    x = 9 ∧ z = 0 := by
  have hzZero : z = 0 := by omega
  have hResidue : (x + 1) % 10 = 0 := by
    simp only [hzZero, Nat.add_zero, Nat.reduceMod] at h
    omega
  exact ⟨bounded_zero_residue x hx hResidue, hzZero⟩

private theorem nine_delay_lower (v x z : Nat)
    (hz : z ≤ 1) (hReverse : 0 = (9 + z) / 10)
    (h : v = (x + 1) % 10 + (9 + z) % 10) : 9 ≤ v := by
  have hzZero : z = 0 := by omega
  simp only [hzZero, Nat.add_zero, Nat.reduceMod] at h
  omega

/-- This exact growing prefix forces its seventh output to be at least nine. -/
theorem seven_eleven_eleven_thirteen_five_nine_seventh_lower
    (v : Nat) (s : List Nat)
    (h : OverflowTail [11,11,13,5,9,v] s 16 1 1) : 9 ≤ v := by
  obtain ⟨A,p,s1,_hs0,hA,hp,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨r0,hr0,hrev0⟩ := tail0.outer_carry
  obtain ⟨hAform,hAlow⟩ := growing_source_balance 7 4 1 A p r0
    (by decide) (by decide) (by decide) hA hp hr0 hy0 hv0 hrev0
  rw [hAlow,hAform] at tail0
  obtain ⟨B,q,s2,_hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨hBform,hBlow⟩ := growing_source_balance 4 7 p B q r1
    (by decide) (by decide) hp hB hq hr1 hy1 hv1 hrev1
  rw [hBlow,hBform] at tail1
  obtain ⟨C,r,s3,_hs2,hC,hr,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨hCform,hClow⟩ := growing_source_balance 7 6 q C r r2
    (by decide) (by decide) hq hC hr hr2 hy2 hv2 hrev2
  rw [hClow,hCform] at tail2
  obtain ⟨D,z,s4,_hs3,hD,hz,_hy3,hv3,tail3⟩ := overflow_uncons tail2
  have hBoundary := five_boundary D r z (by omega) (by omega) (by omega) hv3
  obtain ⟨hrOne,hD9,hzZero⟩ := hBoundary
  rw [hrOne,hD9,hzZero] at tail3
  change OverflowTail [9,v] s4 9 1 0 at tail3
  obtain ⟨E,w,s5,_hs4,hE,hw,hy4,hv4,tail4⟩ := overflow_uncons tail3
  obtain ⟨hE9,hwZero⟩ := nine_boundary E w (by omega) (by omega)
    (by simpa only [SevenColumn.carry] using hy4.symm) hv4
  rw [hE9,hwZero] at tail4
  change OverflowTail [v] s5 9 1 0 at tail4
  obtain ⟨F,x,_s6,_hs5,_hF,hx,hy5,hv5,_tail5⟩ := overflow_uncons tail4
  exact nine_delay_lower v F x (by omega)
    (by simpa only [SevenColumn.carry] using hy5.symm) hv5

/-- No age premise is added: the existing actual seven-high theorem supplies the growing row. -/
theorem actual_seven_eleven_eleven_thirteen_five_nine_seventh_lower
    (t L : Nat) (d : Nat → Nat)
    (hL : 8 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = [7,11,11,13,5,9]) :
    9 ≤ columnSum d L 6 := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have h5 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  change columnSum d L 0 = 7 at h0
  change columnSum d L 1 = 11 at h1
  change columnSum d L 2 = 11 at h2
  change columnSum d L 3 = 13 at h3
  change columnSum d L 4 = 5 at h4
  change columnSum d L 5 = 9 at h5
  have hp7 : wordPrefix (columnSum d L) 7 =
      [7,11,11,13,5,9,columnSum d L 6] := by
    change [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5,columnSum d L 6] =
      [7,11,11,13,5,9,columnSum d L 6]
    rw [h0,h1,h2,h3,h4,h5]
  obtain ⟨e,K,he,_hw,hcols,ho,hKL⟩ :=
    actual_seven_high_growing_predecessor t L 11 d (by omega) hd h0 h1 (Or.inl rfl)
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  have himage : wordPrefix (nextColumns q K) 7 = wordPrefix (columnSum d L) 7 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5,nextColumns q K 6] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
       columnSum d L 3,columnSum d L 4,columnSum d L 5,columnSum d L 6]
    rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
      hcols 3 (by omega),hcols 4 (by omega),hcols 5 (by omega),hcols 6 (by omega)]
  have hip := himage.trans hp7
  have hip4 : wordPrefix (nextColumns q K) 4 = [7,11,11,13] := by
    have hh := congrArg (fun xs : List Nat => xs.take 4) hip
    exact hh
  have hhead : q 0 = 16 :=
    (growing_four_frame 7 11 11 13 (by decide) (by decide)
      q K hq (by omega) ho hip4).1
  have htail := actual_overflowTail q K 1 6 hq (by decide) (by omega) ho
  have hidx : K - 1 + 1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 6) (segment q 1 6)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hrest := congrArg List.tail hip
  change segment (nextColumns q K) 1 6 = [11,11,13,5,9,columnSum d L 6] at hrest
  rw [hrest,hhead] at htail
  exact seven_eleven_eleven_thirteen_five_nine_seventh_lower _ _ htail

private theorem eleven_from_five_back_zero (b : Nat) (hb : b ≤ 1)
    (h : 11 = (5 + 1) % 10 + (5 + b) % 10) : b = 0 := by
  rcases bit_cases b hb with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at h <;> omega

private theorem eighteen_flat_nine (x b : Nat)
    (hBack : 0 = (x + b) / 10)
    (hEmit : 18 = x % 10 + (x + b) % 10) :
    x = 9 ∧ b = 0 := by
  have hx : x < 10 := by omega
  have hxb : x + b < 10 := by omega
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hxb] at hEmit
  omega

private theorem reverse_zero_with_nine_lower (x b : Nat)
    (hLower : 9 ≤ x) (hBack : 0 = (x + b) / 10) :
    x = 9 ∧ b = 0 := by omega

/-- Attach the sixth H ports and the exact conditional seventh G value. -/
theorem fixed_flat_sixth_and_seventh
    (h g : Nat → Nat) (J : Nat)
    (hJ : 7 ≤ J) (hh : Admissible J h)
    (hFlat : carry h J = 0)
    (hPrefix : wordPrefix h 5 = [7,11,11,13,5])
    (hG4 : g 4 = 11) (hG5 : g 5 = 18)
    (hMap : ∀ i, i < J → nextColumns h J i = g i) :
    h 5 = 9 ∧ carry h (J - 6) = 0 ∧ carry h 6 = 0 ∧
      (9 ≤ h 6 → g 6 = 18) := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hPrefix
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hPrefix
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hPrefix
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hPrefix
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hPrefix
  change h 0 = 7 at h0
  change h 1 = 11 at h1
  change h 2 = 11 at h2
  change h 3 = 13 at h3
  change h 4 = 5 at h4
  have hLow4 : carry h 4 = 1 := by
    simp only [carry,h0,h1,h2,h3,Nat.reduceAdd,Nat.reduceDiv]
  have hLow5 : carry h 5 = 0 := by
    change (h 4 + carry h 4) / 10 = 0
    rw [h4,hLow4]
  have hb5 := carry_bounded h J hh.2.2.1 (J - 5) (Nat.sub_le J 5)
  have hEmit4 : 11 = (5 + 1) % 10 + (5 + carry h (J - 5)) % 10 := by
    simpa only [hMap 4 (active_seven J 4 hJ (by decide)),hG4,h4,hLow4,
      Nat.sub_sub,Nat.reduceAdd] using
      folded_emission_no_overflow h J 4
        (active_seven J 4 hJ (by decide)) hh.2.2.2.1 hFlat
  have hBack5 : carry h (J - 5) = 0 := eleven_from_five_back_zero _ hb5 hEmit4
  have hReverse5 : 0 = (h 5 + carry h (J - 6)) / 10 := by
    simpa only [hBack5,Nat.sub_sub,Nat.reduceAdd] using
      (folded_carry_transition h J 5
        (active_seven J 5 hJ (by decide)) hh.2.2.2.1).2
  have hEmit5 : 18 = h 5 % 10 + (h 5 + carry h (J - 6)) % 10 := by
    simpa only [hMap 5 (active_seven J 5 hJ (by decide)),hG5,hLow5,
      Nat.add_zero,Nat.sub_sub,Nat.reduceAdd] using
      folded_emission_no_overflow h J 5
        (active_seven J 5 hJ (by decide)) hh.2.2.2.1 hFlat
  obtain ⟨hFive,hBack6⟩ := eighteen_flat_nine _ _ hReverse5 hEmit5
  have hLow6 : carry h 6 = 0 := by
    change (h 5 + carry h 5) / 10 = 0
    rw [hFive,hLow5]
  refine ⟨hFive,hBack6,hLow6,?_⟩
  intro hLower
  have hReverse6 : 0 = (h 6 + carry h (J - 7)) / 10 := by
    simpa only [hBack6,Nat.sub_sub,Nat.reduceAdd] using
      (folded_carry_transition h J 6
        (active_seven J 6 hJ (by decide)) hh.2.2.2.1).2
  obtain ⟨hSix,hBack7⟩ := reverse_zero_with_nine_lower _ _ hLower hReverse6
  have hEmit6 := folded_emission_no_overflow h J 6
    (active_seven J 6 hJ (by decide)) hh.2.2.2.1 hFlat
  simpa only [hMap 6 (active_seven J 6 hJ (by decide)),hSix,hLow6,hBack7,
    Nat.sub_sub,Nat.reduceAdd,Nat.add_zero,Nat.reduceMod] using hEmit6

private theorem sixteen_one_seventh_core
    (f e c r bG sG sF bE sE sC sR : Nat)
    (hsG : sG ≤ 1) (hsF : sF ≤ 1) (hsE : sE ≤ 1)
    (hsC : sC ≤ 1) (hsR : sR ≤ 1)
    (hGB : bG = (18 + sG) / 10)
    (hGF : f = (18 + 1) % 10 + (18 + bG) % 10)
    (hFE : e = (f + 1) % 10 + (f + sF) % 10)
    (hEB : bE = (e + sE) / 10)
    (hEC : c = e % 10 + (4 + bE) % 10)
    (hCR : r = c % 10 + (c + sC) % 10)
    (hRB : 1 = (r + sR) / 10) : False := by
  have hBGOne : bG = 1 := by omega
  have hF18 : f = 18 := by
    simpa only [hBGOne,Nat.reduceAdd,Nat.reduceMod] using hGF
  have hECases : e = 17 ∨ e = 18 := by
    rcases bit_cases sF hsF with rfl | rfl <;>
      simp only [hF18,Nat.reduceAdd,Nat.reduceMod] at hFE <;> omega
  have hBEOne : bE = 1 := by
    rcases hECases with h17 | h18 <;> omega
  have hCCases : c = 12 ∨ c = 13 := by
    rcases hECases with h17 | h18
    · simp only [h17,hBEOne,Nat.reduceAdd,Nat.reduceMod] at hEC
      omega
    · simp only [h18,hBEOne,Nat.reduceAdd,Nat.reduceMod] at hEC
      omega
  have hRUpper : r ≤ 7 := by
    rcases hCCases with rfl | rfl <;>
      rcases bit_cases sC hsC with rfl | rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at hCR <;> omega
  omega

/-- Exact seventh-column emissions contradict the already fixed R reflected carry. -/
theorem sixteen_one_seventh_scalars
    (f e c r bG sG sF bE sE sC sR : Nat)
    (hsG : sG ≤ 1) (hsF : sF ≤ 1) (hsE : sE ≤ 1)
    (hsC : sC ≤ 1) (hsR : sR ≤ 1)
    (hGB : bG = (18 + sG) / 10)
    (hGF : f = (18 + 1) % 10 + (18 + bG) % 10)
    (hFE : e = (f + 1) % 10 + (f + sF) % 10)
    (hEB : bE = (e + sE) / 10)
    (hEC : c = e % 10 + (4 + bE) % 10)
    (hCR : r = c % 10 + (c + sC) % 10)
    (hRB : 1 = (r + sR) / 10) : False := by
  exact sixteen_one_seventh_core f e c r bG sG sF bE sE sC sR
    hsG hsF hsE hsC hsR hGB hGF hFE hEB hEC hCR hRB

/-- A SAME-row seventh-column contradiction after the exact G6=18 attachment. -/
theorem physical_sixteen_one_seventh_impossible
    (g f e c r : Nat → Nat) (J M C : Nat)
    (hJ : 7 ≤ J) (hJM : J + 1 = M) (hMC : M + 1 = C)
    (hg : Admissible J g) (hf : Admissible M f) (he : Admissible M e)
    (hc : Admissible C c) (hr : Admissible C r)
    (hGrowG : carry g J = 1) (hFlatF : carry f M = 0)
    (hGrowE : carry e M = 1) (hFlatC : carry c C = 0)
    (hGF : ∀ i, i < M → nextColumns g J i = f i)
    (hFE : ∀ i, i < M → nextColumns f M i = e i)
    (hEC : ∀ i, i < C → nextColumns e M i = c i)
    (hCR : ∀ i, i < C → nextColumns c C i = r i)
    (hPorts : OneSixteenSixthPorts g f e c r J M C)
    (hG6 : g 6 = 18) : False := by
  have hM7 : 7 ≤ M := by omega
  have hC7 : 7 ≤ C := by omega
  have hJ6 := active_seven J 6 hJ (by decide)
  have hM6 := active_seven M 6 hM7 (by decide)
  have hC6 := active_seven C 6 hC7 (by decide)
  obtain ⟨hG5,_hGB5,hGL6,_hF5,_hFB6,hFL6,hE5,_hEB5,hEL6,
    _hC5,_hCB5,_hCB6,hCL6,_hR5,hRB6,_hRL6⟩ := hPorts
  have hsG := carry_bounded g J hg.2.2.1 (J - 7) (Nat.sub_le J 7)
  have hsF := carry_bounded f M hf.2.2.1 (M - 7) (Nat.sub_le M 7)
  have hsE := carry_bounded e M he.2.2.1 (M - 7) (Nat.sub_le M 7)
  have hsC := carry_bounded c C hc.2.2.1 (C - 7) (Nat.sub_le C 7)
  have hsR := carry_bounded r C hr.2.2.1 (C - 7) (Nat.sub_le C 7)
  have hGB : carry g (J - 6) = (18 + carry g (J - 7)) / 10 := by
    simpa only [hG6,Nat.sub_sub,Nat.reduceAdd] using
      (folded_carry_transition g J 6 hJ6 hg.2.2.2.1).2
  have hGD : extended g J (J - 6) = (18 + carry g (J - 6)) % 10 := by
    simpa only [hG5,Nat.sub_sub,Nat.reduceAdd] using
      folded_delay_update g J 5 (active_seven J 5 hJ (by decide)) hg.2.2.2.1
  have hGE := folded_emission_overflow g J 6 hJ6 hGrowG
  rw [hGF 6 hM6,hG6,hGL6,hGD] at hGE
  have hFEq : e 6 = (f 6 + 1) % 10 + (f 6 + carry f (M - 7)) % 10 := by
    simpa only [hFE 6 hM6,hFL6,Nat.sub_sub,Nat.reduceAdd] using
      folded_emission_no_overflow f M 6 hM6 hf.2.2.2.1 hFlatF
  have hEB : carry e (M - 6) = (e 6 + carry e (M - 7)) / 10 := by
    simpa only [Nat.sub_sub,Nat.reduceAdd] using
      (folded_carry_transition e M 6 hM6 he.2.2.2.1).2
  have hED : extended e M (M - 6) = (4 + carry e (M - 6)) % 10 := by
    simpa only [hE5,Nat.sub_sub,Nat.reduceAdd] using
      folded_delay_update e M 5 (active_seven M 5 hM7 (by decide)) he.2.2.2.1
  have hEE := folded_emission_overflow e M 6 hM6 hGrowE
  rw [hEC 6 hC6,hEL6,hED] at hEE
  simp only [Nat.add_zero] at hEE
  have hCE : r 6 = c 6 % 10 + (c 6 + carry c (C - 7)) % 10 := by
    simpa only [hCR 6 hC6,hCL6,Nat.add_zero,Nat.sub_sub,Nat.reduceAdd] using
      folded_emission_no_overflow c C 6 hC6 hc.2.2.2.1 hFlatC
  have hRB : 1 = (r 6 + carry r (C - 7)) / 10 := by
    simpa only [hRB6,Nat.sub_sub,Nat.reduceAdd] using
      (folded_carry_transition r C 6 hC6 hr.2.2.2.1).2
  exact sixteen_one_seventh_scalars
    (f 6) (e 6) (c 6) (r 6) (carry g (J - 6)) (carry g (J - 7))
    (carry f (M - 7)) (carry e (M - 6)) (carry e (M - 7))
    (carry c (C - 7)) (carry r (C - 7))
    hsG hsF hsE hsC hsR hGB hGE hFEq hEB hEE hCE hRB

#print axioms seven_eleven_eleven_thirteen_five_nine_seventh_lower
#print axioms actual_seven_eleven_eleven_thirteen_five_nine_seventh_lower
#print axioms fixed_flat_sixth_and_seventh
#print axioms sixteen_one_seventh_scalars
#print axioms physical_sixteen_one_seventh_impossible
end P196.Direct196Nongrowth.Earlier000SixteenOneSeventhObstruction
