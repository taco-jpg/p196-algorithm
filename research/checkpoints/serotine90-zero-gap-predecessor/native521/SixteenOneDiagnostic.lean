import P196.Direct196Nongrowth.Earlier000OlderZeroFifthRaw

/-! SOURCE_ONLY_UNCOMPILED.
The SAME epsilon-one G/F/E/C/R sixth column in the B16 branch.
The complete F fifth-port predicate is retained before the new ports. -/
namespace P196.Direct196Nongrowth.Earlier000SixteenOneSixth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000OlderZeroFifthRaw
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

#eval IO.eprintln "SIXTEEN_ONE_SECTION_01"

private theorem bit_cases (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by omega

#eval IO.eprintln "SIXTEEN_ONE_SECTION_02"

private theorem sixth_active (L i : Nat) (hL : 6 ≤ L) (hi : i ≤ 5) :
    i < L := by omega

#eval IO.eprintln "SIXTEEN_ONE_SECTION_03"

private theorem later_widths (J M C : Nat)
    (hJ : 6 ≤ J) (hJM : J + 1 = M) (hMC : M + 1 = C) :
    6 ≤ M ∧ 6 ≤ C := by omega

#eval IO.eprintln "SIXTEEN_ONE_SECTION_04"

private theorem four_quotient_zero (x y : Nat) (hx : x = 4) (hy : y ≤ 1) :
    (x + y) / 10 = 0 := by omega

#eval IO.eprintln "SIXTEEN_ONE_SECTION_05"

private theorem sixth_f_upper (g f bG : Nat) (hbG : bG ≤ 1)
    (hGF : f = (g + 1) % 10 + (11 + bG) % 10) : f ≤ 11 := by
  have hResidueBound := Nat.mod_lt (g + 1) (by decide : 0 < 10)
  rcases bit_cases bG hbG with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hGF <;> omega

#eval IO.eprintln "SIXTEEN_ONE_SECTION_06"

private theorem sixth_f_cases (f sF : Nat) (hsF : sF ≤ 1)
    (hUpper : f ≤ 11) (hBack : 1 = (f + sF) / 10) :
    f = 9 ∨ f = 10 ∨ f = 11 := by omega

#eval IO.eprintln "SIXTEEN_ONE_SECTION_07"

private theorem sixth_e_upper (f e sF : Nat) (hsF : sF ≤ 1)
    (hCases : f = 9 ∨ f = 10 ∨ f = 11)
    (hBack : 1 = (f + sF) / 10)
    (hFE : e = (f + 1) % 10 + (f + sF) % 10) : e ≤ 4 := by
  rcases hCases with rfl | rfl | rfl <;>
    rcases bit_cases sF hsF with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod] at hFE hBack <;> omega

#eval IO.eprintln "SIXTEEN_ONE_SECTION_08"

private theorem four_plus_bit_lt_ten (x y : Nat)
    (hx : x ≤ 4) (hy : y ≤ 1) : x + y < 10 := by omega

#eval IO.eprintln "SIXTEEN_ONE_SECTION_09"

private theorem sixth_tail_linear (e c r sC sR : Nat)
    (hE : e ≤ 4) (hC : c = e) (hsC : sC ≤ 1) (hsR : sR ≤ 1)
    (hR : r = 2*c+sC) (hBack : 1 = (r+sR)/10) :
    e = 4 ∧ c = 4 ∧ sC = 1 ∧ r = 9 ∧ sR = 1 := by omega

#eval IO.eprintln "SIXTEEN_ONE_SECTION_10"

private theorem sixth_small_tail (e c r sE sC sR : Nat)
    (hE : e ≤ 4) (hsE : sE ≤ 1) (hsC : sC ≤ 1) (hsR : sR ≤ 1)
    (hEC : c = e % 10 + ((e+sE)/10)%10)
    (hCR : r = c % 10 + (c+sC)%10)
    (hBack : 1 = (r+sR)/10) :
    e = 4 ∧ c = 4 ∧ sC = 1 ∧ r = 9 ∧ sR = 1 := by
  have hELt : e < 10 := Nat.lt_of_le_of_lt hE (by decide)
  have hQuot : (e+sE)/10 = 0 :=
    Nat.div_eq_of_lt (four_plus_bit_lt_ten e sE hE hsE)
  have hCE : c = e := by
    simpa only [hQuot, Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt hELt] using hEC
  have hC : c ≤ 4 := by simpa only [hCE] using hE
  have hCLt : c < 10 := Nat.lt_of_le_of_lt hC (by decide)
  have hCSLt := four_plus_bit_lt_ten c sC hC hsC
  have hR : r = 2*c+sC := by
    simpa only [Nat.mod_eq_of_lt hCLt, Nat.mod_eq_of_lt hCSLt,
      Nat.two_mul, Nat.add_assoc] using hCR
  exact sixth_tail_linear e c r sC sR hE hCE hsC hsR hR hBack

#eval IO.eprintln "SIXTEEN_ONE_SECTION_11"

private theorem sixth_f_from_four (f sF : Nat) (hsF : sF ≤ 1)
    (hCases : f = 9 ∨ f = 10 ∨ f = 11)
    (hFE : 4 = (f+1)%10+(f+sF)%10) : f = 11 ∧ sF = 1 := by
  rcases hCases with rfl | rfl | rfl <;>
    rcases bit_cases sF hsF with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hFE <;> omega

#eval IO.eprintln "SIXTEEN_ONE_SECTION_12"

private theorem sixth_g_from_eleven (g bG sG : Nat)
    (hG : g ≤ 18) (hbG : bG ≤ 1) (hsG : sG ≤ 1)
    (hBack : bG = (g+sG)/10)
    (hGF : 11 = (g+1)%10+(11+bG)%10) : g = 18 ∧ bG = 1 := by
  have hResidueBound := Nat.mod_lt (g+1) (by decide : 0 < 10)
  have hB : bG = 1 := by
    rcases bit_cases bG hbG with hZero | hOne
    · simp only [hZero, Nat.reduceAdd, Nat.reduceMod] at hGF
      omega
    · exact hOne
  have hResidue : (g+1)%10 = 9 := by
    simp only [hB, Nat.reduceAdd, Nat.reduceMod] at hGF
    omega
  have hQuotBound : (g+1)/10 ≤ 1 := by omega
  have hDivision := Nat.mod_add_div (g+1) 10
  have hExact : g = 18 := by
    rcases bit_cases ((g+1)/10) hQuotBound with hZero | hOne <;> omega
  exact ⟨hExact,hB⟩

#eval IO.eprintln "SIXTEEN_ONE_SECTION_13"

private theorem one_sixteen_sixth_core
    (g f e c r bG sG sF sE sC sR : Nat)
    (hG : g ≤ 18) (hbG : bG ≤ 1) (hsG : sG ≤ 1)
    (hsF : sF ≤ 1) (hsE : sE ≤ 1) (hsC : sC ≤ 1) (hsR : sR ≤ 1)
    (hGBack : bG = (g + sG) / 10)
    (hGF : f = (g + 1) % 10 + (11 + bG) % 10)
    (hFBack : 1 = (f + sF) / 10)
    (hFE : e = (f + 1) % 10 + (f + sF) % 10)
    (hEC : c = e % 10 + ((e + sE) / 10) % 10)
    (hCR : r = c % 10 + (c + sC) % 10)
    (hRBack : 1 = (r + sR) / 10) :
    g = 18 ∧ bG = 1 ∧ f = 11 ∧ sF = 1 ∧
    e = 4 ∧ c = 4 ∧ sC = 1 ∧ r = 9 ∧ sR = 1 := by
  have hFUpper := sixth_f_upper g f bG hbG hGF
  have hFCases := sixth_f_cases f sF hsF hFUpper hFBack
  have hEUpper := sixth_e_upper f e sF hsF hFCases hFBack hFE
  have hTail := sixth_small_tail e c r sE sC sR hEUpper hsE hsC hsR hEC hCR hRBack
  have hFExact := sixth_f_from_four f sF hsF hFCases (hTail.1.symm.trans hFE)
  have hGExact := sixth_g_from_eleven g bG sG hG hbG hsG hGBack (hFExact.1.symm.trans hGF)
  exact ⟨hGExact.1,hGExact.2,hFExact.1,hFExact.2,
    hTail.1,hTail.2.1,hTail.2.2.1,hTail.2.2.2.1,hTail.2.2.2.2⟩

/-- Exact symbolic solution using the actual ordinary and reflected carries. -/
#eval IO.eprintln "SIXTEEN_ONE_SECTION_14"

theorem one_sixteen_sixth_scalars
    (g f e c r bG sG sF sE sC sR : Nat)
    (hG : g ≤ 18) (hbG : bG ≤ 1) (hsG : sG ≤ 1)
    (hsF : sF ≤ 1) (hsE : sE ≤ 1) (hsC : sC ≤ 1) (hsR : sR ≤ 1)
    (hGBack : bG = (g + sG) / 10)
    (hGF : f = (g + 1) % 10 + (11 + bG) % 10)
    (hFBack : 1 = (f + sF) / 10)
    (hFE : e = (f + 1) % 10 + (f + sF) % 10)
    (hEC : c = e % 10 + ((e + sE) / 10) % 10)
    (hCR : r = c % 10 + (c + sC) % 10)
    (hRBack : 1 = (r + sR) / 10) :
    g = 18 ∧ bG = 1 ∧ f = 11 ∧ sF = 1 ∧
    e = 4 ∧ c = 4 ∧ sC = 1 ∧ r = 9 ∧ sR = 1 := by
  exact one_sixteen_sixth_core g f e c r bG sG sF sE sC sR
    hG hbG hsG hsF hsE hsC hsR hGBack hGF hFBack hFE hEC hCR hRBack

#eval IO.eprintln "SIXTEEN_ONE_SECTION_15"

def OneSixteenSixthPorts (g f e c r : Nat → Nat) (J M C : Nat) : Prop :=
    g 5 = 18 ∧ carry g (J - 5) = 1 ∧ carry g 6 = 1 ∧
    f 5 = 11 ∧ carry f (M - 6) = 1 ∧ carry f 6 = 1 ∧
    e 5 = 4 ∧ carry e (M - 5) = 0 ∧ carry e 6 = 0 ∧
    c 5 = 4 ∧ carry c (C - 5) = 0 ∧ carry c (C - 6) = 1 ∧ carry c 6 = 0 ∧
    r 5 = 9 ∧ carry r (C - 6) = 1 ∧ carry r 6 = 0

/-- Every value and carry is attached to the SAME supplied rows and exact widths. -/
#eval IO.eprintln "SIXTEEN_ONE_SECTION_16"

theorem physical_one_sixteen_sixth
    (g f e c r : Nat → Nat) (J M C : Nat)
    (hJ : 6 ≤ J) (hJM : J + 1 = M) (hMC : M + 1 = C)
    (hg : Admissible J g) (hf : Admissible M f) (he : Admissible M e)
    (hc : Admissible C c) (hr : Admissible C r)
    (hGrowG : carry g J = 1) (hFlatF : carry f M = 0)
    (hGrowE : carry e M = 1) (hFlatC : carry c C = 0)
    (hG4 : g 4 = 11) (hGLow5 : carry g 5 = 1)
    (hFPorts : ZeroFifthIncomingPorts f M 1)
    (hE4 : e 4 = 0) (hELow5 : carry e 5 = 0)
    (hCLow5 : carry c 5 = 0) (hRLow5 : carry r 5 = 0)
    (hRBack5 : carry r (C - 5) = 1)
    (hGF : ∀ i, i < M → nextColumns g J i = f i)
    (hFE : ∀ i, i < M → nextColumns f M i = e i)
    (hEC : ∀ i, i < C → nextColumns e M i = c i)
    (hCR : ∀ i, i < C → nextColumns c C i = r i) :
    ZeroFifthIncomingPorts f M 1 ∧ OneSixteenSixthPorts g f e c r J M C := by
  have hWidths := later_widths J M C hJ hJM hMC
  have hM6 := hWidths.1
  have hC6 := hWidths.2
  have hJ5 := sixth_active J 5 hJ (by decide)
  have hM5 := sixth_active M 5 hM6 (by decide)
  have hC5 := sixth_active C 5 hC6 (by decide)
  have hBoundG := hg.2.2.1 5 hJ5
  have hbG := carry_bounded g J hg.2.2.1 (J - 5) (Nat.sub_le J 5)
  have hsG := carry_bounded g J hg.2.2.1 (J - 6) (Nat.sub_le J 6)
  have hsF := carry_bounded f M hf.2.2.1 (M - 6) (Nat.sub_le M 6)
  have hsE := carry_bounded e M he.2.2.1 (M - 6) (Nat.sub_le M 6)
  have hsC := carry_bounded c C hc.2.2.1 (C - 6) (Nat.sub_le C 6)
  have hsR := carry_bounded r C hr.2.2.1 (C - 6) (Nat.sub_le C 6)
  have hFLow5 : carry f 5 = 1 := hFPorts.2.1
  have hFBack5 : carry f (M - 5) = 1 := hFPorts.2.2.1
  have hGB : carry g (J - 5) = (g 5 + carry g (J - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition g J 5 hJ5 hg.2.2.2.1).2
  have hGD : extended g J (J - 5) = (11 + carry g (J - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG4] using
      folded_delay_update g J 4 (sixth_active J 4 hJ (by decide)) hg.2.2.2.1
  have hGE := folded_emission_overflow g J 5 hJ5 hGrowG
  rw [hGF 5 hM5, hGLow5, hGD] at hGE
  have hFB : 1 = (f 5 + carry f (M - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hFBack5] using
      (folded_carry_transition f M 5 hM5 hf.2.2.2.1).2
  have hFEq : e 5 = (f 5 + 1) % 10 + (f 5 + carry f (M - 6)) % 10 := by
    simpa only [hFE 5 hM5, hFLow5, Nat.sub_sub, Nat.reduceAdd] using
      folded_emission_no_overflow f M 5 hM5 hf.2.2.2.1 hFlatF
  have hEB : carry e (M - 5) = (e 5 + carry e (M - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition e M 5 hM5 he.2.2.2.1).2
  have hED : extended e M (M - 5) = (e 4 + carry e (M - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update e M 4 (sixth_active M 4 hM6 (by decide)) he.2.2.2.1
  have hEE := folded_emission_overflow e M 5 hM5 hGrowE
  rw [hEC 5 hC5, hELow5, hED, hE4] at hEE
  simp only [Nat.add_zero, Nat.zero_add] at hEE
  rw [hEB] at hEE
  have hCE : r 5 = c 5 % 10 + (c 5 + carry c (C - 6)) % 10 := by
    simpa only [hCR 5 hC5, hCLow5, Nat.add_zero, Nat.sub_sub, Nat.reduceAdd] using
      folded_emission_no_overflow c C 5 hC5 hc.2.2.2.1 hFlatC
  have hRB : 1 = (r 5 + carry r (C - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRBack5] using
      (folded_carry_transition r C 5 hC5 hr.2.2.2.1).2
  obtain ⟨hG5, hGB5, hF5, hFB6, hE5, hC5Value, hCB6, hR5, hRB6⟩ :=
    one_sixteen_sixth_scalars
      (g 5) (f 5) (e 5) (c 5) (r 5) (carry g (J - 5))
      (carry g (J - 6)) (carry f (M - 6)) (carry e (M - 6))
      (carry c (C - 6)) (carry r (C - 6))
      hBoundG hbG hsG hsF hsE hsC hsR hGB hGE hFB hFEq hEE hCE hRB
  have hGL6 : carry g 6 = 1 := by
    change (g 5 + carry g 5) / 10 = 1
    rw [hG5, hGLow5]
  have hFL6 : carry f 6 = 1 := by
    change (f 5 + carry f 5) / 10 = 1
    rw [hF5, hFLow5]
  have hEB5 : carry e (M - 5) = 0 :=
    hEB.trans (four_quotient_zero _ _ hE5 hsE)
  have hEL6 : carry e 6 = 0 := by
    change (e 5 + carry e 5) / 10 = 0
    rw [hE5, hELow5]
  have hCB5 : carry c (C - 5) = 0 := by
    have h := (folded_carry_transition c C 5 hC5 hc.2.2.2.1).2
    have hNormalized : carry c (C - 5) = (c 5 + carry c (C - 6)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using h
    exact hNormalized.trans (four_quotient_zero _ _ hC5Value hsC)
  have hCL6 : carry c 6 = 0 := by
    change (c 5 + carry c 5) / 10 = 0
    rw [hC5Value, hCLow5]
  have hRL6 : carry r 6 = 0 := by
    change (r 5 + carry r 5) / 10 = 0
    rw [hR5, hRLow5]
  exact ⟨hFPorts, hG5, hGB5, hGL6, hF5, hFB6, hFL6,
    hE5, hEB5, hEL6, hC5Value, hCB5, hCB6, hCL6, hR5, hRB6, hRL6⟩

#print axioms one_sixteen_sixth_scalars
#print axioms physical_one_sixteen_sixth
end P196.Direct196Nongrowth.Earlier000SixteenOneSixth
