import P196.Actual196TwoFourteenOuterOneZeroFiveFamilyTenNineZeroMode

/-!
Four exact nongrowing steps from the SAME fixed source.
Only the emitted-nine source ambiguity is split. Every zero-output frame
retains its lower and reverse carries. These are symbolic scalar proofs;
no inverse census or actual-orbit enumeration is used.
Source-only candidate; Root owns strict Lean execution.
-/
namespace Actual196TwoFourteenOuterOneZero

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem fixed_zero_emission_source (a x y z : Nat)
    (_ha : a < 19) (hx : x < 2) (hz : z < 2)
    (hc : SevenColumn.carry a z = y)
    (he : 0 = lowDigit a x + lowDigit a z) :
    a = 10*y-x ∧ z = x ∧ SevenColumn.carry a x = y ∧ x ≤ y := by
  have hd0 := Nat.mod_add_div (a+x) 10
  have hd1 := Nat.mod_add_div (a+z) 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
  refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem fixed_nine_emission_sources (a x y z : Nat)
    (ha : a < 19) (hx : x < 2) (_hy : y < 2) (hz : z < 2)
    (hc : SevenColumn.carry a z = y)
    (he : 9 = lowDigit a x + lowDigit a z) :
    (a = 9 ∧ z = y ∧ x+y = 1 ∧ SevenColumn.carry a x = x) ∨
    (a = 4+10*y ∧ x+z = 1 ∧ SevenColumn.carry a x = y) := by
  by_cases h9 : a = 9
  · left
    refine ⟨h9,?_,?_,?_⟩ <;>
      simp only [h9,SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega
  · right
    by_cases hsmall : a < 9
    · simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
      refine ⟨?_,?_,?_⟩ <;> omega
    · have hlarge : 10 ≤ a := by omega
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
      refine ⟨?_,?_,?_⟩ <;> omega

private theorem fixed_s_nongrowing_source
    (s : List Nat) (h : NoOverflow [16,8,3,9,0] s 0 0) :
    s = [8,4,1,9,10] ∨ s = [8,4,1,14,9] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨he0,hzp0,hl0⟩ := nongrowing_inverse_unique 16 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 8 := by simpa using he0
  have hp0 : z0 = 0 := by simpa using hzp0
  rw [hl0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨he1,hzp1,hl1⟩ := nongrowing_inverse_unique 8 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 4 := by simpa using he1
  have hp1 : z1 = 0 := by simpa using hzp1
  rw [hl1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨he2,hzp2,hl2⟩ := nongrowing_inverse_unique 3 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 1 := by simpa using he2
  have hp2 : z2 = 1 := by simpa using hzp2
  rw [hl2,hp2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  rcases fixed_nine_emission_sources a3 0 1 z3
      ha3 (by decide) (by decide) hz3 hy3 hv3 with
    ⟨h3,hp3,hsum3,hl3⟩ | ⟨he3,hsum3,hl3⟩
  · rw [hl3,hp3] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨he4,hzp4,hl4,_hle4⟩ := fixed_zero_emission_source a4 0 1 z4
      ha4 (by decide) hz4 hy4 hv4
    have h4 : a4 = 10 := by simpa using he4
    have hp4 : z4 = 0 := hzp4
    rw [hl4,hp4] at tail4
    cases tail4
    exact Or.inl (by rw [hs0,h0,hs1,h1,hs2,h2,hs3,h3,hs4,h4])
  · have h3 : a3 = 14 := by simpa using he3
    have hp3 : z3 = 1 := by omega
    rw [hl3,hp3] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨he4,hzp4,hl4,_hle4⟩ := fixed_zero_emission_source a4 1 1 z4
      ha4 (by decide) hz4 hy4 hv4
    have h4 : a4 = 9 := by simpa using he4
    have hp4 : z4 = 1 := hzp4
    rw [hl4,hp4] at tail4
    cases tail4
    exact Or.inr (by rw [hs0,h0,hs1,h1,hs2,h2,hs3,h3,hs4,h4])

private theorem fixed_r0_nongrowing_source
    (s : List Nat) (h : NoOverflow [8,4,1,9,10] s 0 0) :
    s = [4,2,0,9,15] ∨ s = [4,2,0,14,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨he0,hzp0,hl0⟩ := nongrowing_inverse_unique 8 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 4 := by simpa using he0
  have hp0 : z0 = 0 := by simpa using hzp0
  rw [hl0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨he1,hzp1,hl1⟩ := nongrowing_inverse_unique 4 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 2 := by simpa using he1
  have hp1 : z1 = 0 := by simpa using hzp1
  rw [hl1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨he2,hzp2,hl2⟩ := nongrowing_inverse_unique 1 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 0 := by simpa using he2
  have hp2 : z2 = 1 := by simpa using hzp2
  rw [hl2,hp2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  rcases fixed_nine_emission_sources a3 0 1 z3
      ha3 (by decide) (by decide) hz3 hy3 hv3 with
    ⟨h3,hp3,hsum3,hl3⟩ | ⟨he3,hsum3,hl3⟩
  · rw [hl3,hp3] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨he4,hzp4,hl4⟩ := nongrowing_inverse_unique 10 a4 0 1 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
    have h4 : a4 = 15 := by simpa using he4
    have hp4 : z4 = 0 := by simpa using hzp4
    rw [hl4,hp4] at tail4
    cases tail4
    exact Or.inl (by rw [hs0,h0,hs1,h1,hs2,h2,hs3,h3,hs4,h4])
  · have h3 : a3 = 14 := by simpa using he3
    have hp3 : z3 = 1 := by omega
    rw [hl3,hp3] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨he4,hzp4,hl4⟩ := nongrowing_inverse_unique 10 a4 1 1 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
    have h4 : a4 = 14 := by simpa using he4
    have hp4 : z4 = 1 := by simpa using hzp4
    rw [hl4,hp4] at tail4
    cases tail4
    exact Or.inr (by rw [hs0,h0,hs1,h1,hs2,h2,hs3,h3,hs4,h4])

private theorem fixed_r1_nongrowing_source
    (s : List Nat) (h : NoOverflow [8,4,1,14,9] s 0 0) :
    s = [4,2,0,17,9] ∨ s = [4,2,0,17,4] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨he0,hzp0,hl0⟩ := nongrowing_inverse_unique 8 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 4 := by simpa using he0
  have hp0 : z0 = 0 := by simpa using hzp0
  rw [hl0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨he1,hzp1,hl1⟩ := nongrowing_inverse_unique 4 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 2 := by simpa using he1
  have hp1 : z1 = 0 := by simpa using hzp1
  rw [hl1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨he2,hzp2,hl2⟩ := nongrowing_inverse_unique 1 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 0 := by simpa using he2
  have hp2 : z2 = 1 := by simpa using hzp2
  rw [hl2,hp2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨he3,hzp3,hl3⟩ := nongrowing_inverse_unique 14 a3 0 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 17 := by simpa using he3
  have hp3 : z3 = 0 := by simpa using hzp3
  rw [hl3,hp3] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  rcases fixed_nine_emission_sources a4 1 0 z4
      ha4 (by decide) (by decide) hz4 hy4 hv4 with
    ⟨h4,hp4,hsum4,hl4⟩ | ⟨he4,hsum4,hl4⟩
  · rw [hl4,hp4] at tail4
    cases tail4
    exact Or.inl (by rw [hs0,h0,hs1,h1,hs2,h2,hs3,h3,hs4,h4])
  · have h4 : a4 = 4 := by simpa using he4
    have hp4 : z4 = 0 := by omega
    rw [hl4,hp4] at tail4
    cases tail4
    exact Or.inr (by rw [hs0,h0,hs1,h1,hs2,h2,hs3,h3,hs4,h4])

private theorem fixed_t0_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,2,0,9,15] s 0 0) :
    s = [2,1,0,4,17] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨he0,hzp0,hl0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using he0
  have hp0 : z0 = 0 := by simpa using hzp0
  rw [hl0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨he1,hzp1,hl1⟩ := nongrowing_inverse_unique 2 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 1 := by simpa using he1
  have hp1 : z1 = 0 := by simpa using hzp1
  rw [hl1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨he2,hzp2,hl2,_hle2⟩ := fixed_zero_emission_source a2 0 0 z2
    ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 0 := by simpa using he2
  have hp2 : z2 = 0 := hzp2
  rw [hl2,hp2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  rcases fixed_nine_emission_sources a3 0 0 z3
      ha3 (by decide) (by decide) hz3 hy3 hv3 with
    ⟨h3,hp3,hsum3,hl3⟩ | ⟨he3,hsum3,hl3⟩
  · omega
  · have h3 : a3 = 4 := by simpa using he3
    have hp3 : z3 = 1 := by omega
    rw [hl3,hp3] at tail3
    obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
    obtain ⟨he4,hzp4,hl4⟩ := nongrowing_inverse_unique 15 a4 0 1 z4
      (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
    have h4 : a4 = 17 := by simpa using he4
    have hp4 : z4 = 1 := by simpa using hzp4
    rw [hl4,hp4] at tail4
    cases tail4
    exact by rw [hs0,h0,hs1,h1,hs2,h2,hs3,h3,hs4,h4]

private theorem fixed_t1_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,2,0,14,14] s 0 0) :
    s = [2,1,0,7,7] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨he0,hzp0,hl0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using he0
  have hp0 : z0 = 0 := by simpa using hzp0
  rw [hl0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨he1,hzp1,hl1⟩ := nongrowing_inverse_unique 2 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 1 := by simpa using he1
  have hp1 : z1 = 0 := by simpa using hzp1
  rw [hl1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨he2,hzp2,hl2,_hle2⟩ := fixed_zero_emission_source a2 0 0 z2
    ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 0 := by simpa using he2
  have hp2 : z2 = 0 := hzp2
  rw [hl2,hp2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨he3,hzp3,hl3⟩ := nongrowing_inverse_unique 14 a3 0 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 7 := by simpa using he3
  have hp3 : z3 = 0 := by simpa using hzp3
  rw [hl3,hp3] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨he4,hzp4,hl4⟩ := nongrowing_inverse_unique 14 a4 0 0 z4
    (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
  have h4 : a4 = 7 := by simpa using he4
  have hp4 : z4 = 0 := by simpa using hzp4
  rw [hl4,hp4] at tail4
  cases tail4
  exact by rw [hs0,h0,hs1,h1,hs2,h2,hs3,h3,hs4,h4]

private theorem fixed_t2_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,2,0,17,4] s 0 0) :
    s = [2,1,0,8,12] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨he0,hzp0,hl0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using he0
  have hp0 : z0 = 0 := by simpa using hzp0
  rw [hl0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨he1,hzp1,hl1⟩ := nongrowing_inverse_unique 2 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 1 := by simpa using he1
  have hp1 : z1 = 0 := by simpa using hzp1
  rw [hl1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨he2,hzp2,hl2,_hle2⟩ := fixed_zero_emission_source a2 0 0 z2
    ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 0 := by simpa using he2
  have hp2 : z2 = 0 := hzp2
  rw [hl2,hp2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨he3,hzp3,hl3⟩ := nongrowing_inverse_unique 17 a3 0 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 8 := by simpa using he3
  have hp3 : z3 = 1 := by simpa using hzp3
  rw [hl3,hp3] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨he4,hzp4,hl4⟩ := nongrowing_inverse_unique 4 a4 0 1 z4
    (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
  have h4 : a4 = 12 := by simpa using he4
  have hp4 : z4 = 0 := by simpa using hzp4
  rw [hl4,hp4] at tail4
  cases tail4
  exact by rw [hs0,h0,hs1,h1,hs2,h2,hs3,h3,hs4,h4]

private theorem fixed_t3_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,2,0,17,9] s 0 0) :
    s = [2,1,0,8,9] ∨ s = [2,1,0,8,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨he0,hzp0,hl0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using he0
  have hp0 : z0 = 0 := by simpa using hzp0
  rw [hl0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨he1,hzp1,hl1⟩ := nongrowing_inverse_unique 2 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 1 := by simpa using he1
  have hp1 : z1 = 0 := by simpa using hzp1
  rw [hl1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨he2,hzp2,hl2,_hle2⟩ := fixed_zero_emission_source a2 0 0 z2
    ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 0 := by simpa using he2
  have hp2 : z2 = 0 := hzp2
  rw [hl2,hp2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨he3,hzp3,hl3⟩ := nongrowing_inverse_unique 17 a3 0 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 8 := by simpa using he3
  have hp3 : z3 = 1 := by simpa using hzp3
  rw [hl3,hp3] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  rcases fixed_nine_emission_sources a4 0 1 z4
      ha4 (by decide) (by decide) hz4 hy4 hv4 with
    ⟨h4,hp4,hsum4,hl4⟩ | ⟨he4,hsum4,hl4⟩
  · rw [hl4,hp4] at tail4
    cases tail4
    exact Or.inl (by rw [hs0,h0,hs1,h1,hs2,h2,hs3,h3,hs4,h4])
  · have h4 : a4 = 14 := by simpa using he4
    have hp4 : z4 = 1 := by omega
    rw [hl4,hp4] at tail4
    cases tail4
    exact Or.inr (by rw [hs0,h0,hs1,h1,hs2,h2,hs3,h3,hs4,h4])

private theorem fixed_u0_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,1,0,4,17] s 0 0) :
    s = [1,0,10,1,18] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨he0,hzp0,hl0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using he0
  have hp0 : z0 = 0 := by simpa using hzp0
  rw [hl0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨he1,hzp1,hl1⟩ := nongrowing_inverse_unique 1 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 0 := by simpa using he1
  have hp1 : z1 = 1 := by simpa using hzp1
  rw [hl1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨he2,hzp2,hl2,_hle2⟩ := fixed_zero_emission_source a2 0 1 z2
    ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 10 := by simpa using he2
  have hp2 : z2 = 0 := hzp2
  rw [hl2,hp2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨he3,hzp3,hl3⟩ := nongrowing_inverse_unique 4 a3 1 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 1 := by simpa using he3
  have hp3 : z3 = 1 := by simpa using hzp3
  rw [hl3,hp3] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨he4,hzp4,hl4⟩ := nongrowing_inverse_unique 17 a4 0 1 z4
    (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
  have h4 : a4 = 18 := by simpa using he4
  have hp4 : z4 = 1 := by simpa using hzp4
  rw [hl4,hp4] at tail4
  cases tail4
  exact by rw [hs0,h0,hs1,h1,hs2,h2,hs3,h3,hs4,h4]

private theorem fixed_u1_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,1,0,7,7] s 0 0) :
    s = [1,0,10,3,3] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨he0,hzp0,hl0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using he0
  have hp0 : z0 = 0 := by simpa using hzp0
  rw [hl0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨he1,hzp1,hl1⟩ := nongrowing_inverse_unique 1 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 0 := by simpa using he1
  have hp1 : z1 = 1 := by simpa using hzp1
  rw [hl1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨he2,hzp2,hl2,_hle2⟩ := fixed_zero_emission_source a2 0 1 z2
    ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 10 := by simpa using he2
  have hp2 : z2 = 0 := hzp2
  rw [hl2,hp2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨he3,hzp3,hl3⟩ := nongrowing_inverse_unique 7 a3 1 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 3 := by simpa using he3
  have hp3 : z3 = 0 := by simpa using hzp3
  rw [hl3,hp3] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨he4,hzp4,hl4⟩ := nongrowing_inverse_unique 7 a4 0 0 z4
    (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
  have h4 : a4 = 3 := by simpa using he4
  have hp4 : z4 = 1 := by simpa using hzp4
  rw [hl4,hp4] at tail4
  cases tail4
  exact by rw [hs0,h0,hs1,h1,hs2,h2,hs3,h3,hs4,h4]

private theorem fixed_u2_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,1,0,8,12] s 0 0) :
    s = [1,0,10,3,16] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨he0,hzp0,hl0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using he0
  have hp0 : z0 = 0 := by simpa using hzp0
  rw [hl0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨he1,hzp1,hl1⟩ := nongrowing_inverse_unique 1 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 0 := by simpa using he1
  have hp1 : z1 = 1 := by simpa using hzp1
  rw [hl1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨he2,hzp2,hl2,_hle2⟩ := fixed_zero_emission_source a2 0 1 z2
    ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 10 := by simpa using he2
  have hp2 : z2 = 0 := hzp2
  rw [hl2,hp2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨he3,hzp3,hl3⟩ := nongrowing_inverse_unique 8 a3 1 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 3 := by simpa using he3
  have hp3 : z3 = 1 := by simpa using hzp3
  rw [hl3,hp3] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨he4,hzp4,hl4⟩ := nongrowing_inverse_unique 12 a4 0 1 z4
    (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
  have h4 : a4 = 16 := by simpa using he4
  have hp4 : z4 = 0 := by simpa using hzp4
  rw [hl4,hp4] at tail4
  cases tail4
  exact by rw [hs0,h0,hs1,h1,hs2,h2,hs3,h3,hs4,h4]

private theorem fixed_u3_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,1,0,8,9] s 0 0) :
    s = [1,0,10,3,9] ∨ s = [1,0,10,3,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨he0,hzp0,hl0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using he0
  have hp0 : z0 = 0 := by simpa using hzp0
  rw [hl0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨he1,hzp1,hl1⟩ := nongrowing_inverse_unique 1 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 0 := by simpa using he1
  have hp1 : z1 = 1 := by simpa using hzp1
  rw [hl1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨he2,hzp2,hl2,_hle2⟩ := fixed_zero_emission_source a2 0 1 z2
    ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 10 := by simpa using he2
  have hp2 : z2 = 0 := hzp2
  rw [hl2,hp2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨he3,hzp3,hl3⟩ := nongrowing_inverse_unique 8 a3 1 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 3 := by simpa using he3
  have hp3 : z3 = 1 := by simpa using hzp3
  rw [hl3,hp3] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  rcases fixed_nine_emission_sources a4 0 1 z4
      ha4 (by decide) (by decide) hz4 hy4 hv4 with
    ⟨h4,hp4,hsum4,hl4⟩ | ⟨he4,hsum4,hl4⟩
  · rw [hl4,hp4] at tail4
    cases tail4
    exact Or.inl (by rw [hs0,h0,hs1,h1,hs2,h2,hs3,h3,hs4,h4])
  · have h4 : a4 = 14 := by simpa using he4
    have hp4 : z4 = 1 := by omega
    rw [hl4,hp4] at tail4
    cases tail4
    exact Or.inr (by rw [hs0,h0,hs1,h1,hs2,h2,hs3,h3,hs4,h4])

private theorem fixed_u4_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,1,0,8,14] s 0 0) :
    s = [1,0,10,3,17] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨he0,hzp0,hl0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using he0
  have hp0 : z0 = 0 := by simpa using hzp0
  rw [hl0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨he1,hzp1,hl1⟩ := nongrowing_inverse_unique 1 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 0 := by simpa using he1
  have hp1 : z1 = 1 := by simpa using hzp1
  rw [hl1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨he2,hzp2,hl2,_hle2⟩ := fixed_zero_emission_source a2 0 1 z2
    ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 10 := by simpa using he2
  have hp2 : z2 = 0 := hzp2
  rw [hl2,hp2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨he3,hzp3,hl3⟩ := nongrowing_inverse_unique 8 a3 1 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 3 := by simpa using he3
  have hp3 : z3 = 1 := by simpa using hzp3
  rw [hl3,hp3] at tail3
  obtain ⟨a4,z4,_s5,hs4,ha4,hz4,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  obtain ⟨he4,hzp4,hl4⟩ := nongrowing_inverse_unique 14 a4 0 1 z4
    (by decide) (by decide) (by decide) ha4 (by decide) hz4 hy4 hv4
  have h4 : a4 = 17 := by simpa using he4
  have hp4 : z4 = 0 := by simpa using hzp4
  rw [hl4,hp4] at tail4
  cases tail4
  exact by rw [hs0,h0,hs1,h1,hs2,h2,hs3,h3,hs4,h4]

theorem five_family_fixed_s_nongrowing_sources
    (s : List Nat) (h : NoOverflow [16,8,3,9,0] s 0 0) :
    s = [8,4,1,9,10] ∨ s = [8,4,1,14,9] := by
  exact fixed_s_nongrowing_source s h

theorem five_family_fixed_r_nongrowing_sources
    (u v : Nat) (s : List Nat)
    (hc : (u = 9 ∧ v = 10) ∨ (u = 14 ∧ v = 9))
    (h : NoOverflow [8,4,1,u,v] s 0 0) :
    (u = 9 ∧ v = 10 ∧ s = [4,2,0,9,15]) ∨
    (u = 9 ∧ v = 10 ∧ s = [4,2,0,14,14]) ∨
    (u = 14 ∧ v = 9 ∧ s = [4,2,0,17,9]) ∨
    (u = 14 ∧ v = 9 ∧ s = [4,2,0,17,4]) := by
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases fixed_r0_nongrowing_source s h with h0 | h1
    · exact Or.inl (⟨rfl,rfl,h0⟩)
    · exact Or.inr (Or.inl (⟨rfl,rfl,h1⟩))
  · rcases fixed_r1_nongrowing_source s h with h0 | h1
    · exact Or.inr (Or.inr (Or.inl (⟨rfl,rfl,h0⟩)))
    · exact Or.inr (Or.inr (Or.inr (⟨rfl,rfl,h1⟩)))

theorem five_family_fixed_t_nongrowing_sources
    (u v : Nat) (s : List Nat)
    (hc : (u = 9 ∧ v = 15) ∨ (u = 14 ∧ v = 14) ∨ (u = 17 ∧ v = 4) ∨ (u = 17 ∧ v = 9))
    (h : NoOverflow [4,2,0,u,v] s 0 0) :
    (u = 9 ∧ v = 15 ∧ s = [2,1,0,4,17]) ∨
    (u = 14 ∧ v = 14 ∧ s = [2,1,0,7,7]) ∨
    (u = 17 ∧ v = 4 ∧ s = [2,1,0,8,12]) ∨
    (u = 17 ∧ v = 9 ∧ s = [2,1,0,8,9]) ∨
    (u = 17 ∧ v = 9 ∧ s = [2,1,0,8,14]) := by
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl (⟨rfl,rfl,fixed_t0_nongrowing_source s h⟩)
  · exact Or.inr (Or.inl (⟨rfl,rfl,fixed_t1_nongrowing_source s h⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨rfl,rfl,fixed_t2_nongrowing_source s h⟩)))
  · rcases fixed_t3_nongrowing_source s h with h0 | h1
    · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,h0⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,h1⟩))))

theorem five_family_fixed_u_nongrowing_sources
    (u v : Nat) (s : List Nat)
    (hc : (u = 4 ∧ v = 17) ∨ (u = 7 ∧ v = 7) ∨ (u = 8 ∧ v = 12) ∨ (u = 8 ∧ v = 9) ∨ (u = 8 ∧ v = 14))
    (h : NoOverflow [2,1,0,u,v] s 0 0) :
    (u = 4 ∧ v = 17 ∧ s = [1,0,10,1,18]) ∨
    (u = 7 ∧ v = 7 ∧ s = [1,0,10,3,3]) ∨
    (u = 8 ∧ v = 12 ∧ s = [1,0,10,3,16]) ∨
    (u = 8 ∧ v = 9 ∧ s = [1,0,10,3,9]) ∨
    (u = 8 ∧ v = 9 ∧ s = [1,0,10,3,14]) ∨
    (u = 8 ∧ v = 14 ∧ s = [1,0,10,3,17]) := by
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl (⟨rfl,rfl,fixed_u0_nongrowing_source s h⟩)
  · exact Or.inr (Or.inl (⟨rfl,rfl,fixed_u1_nongrowing_source s h⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨rfl,rfl,fixed_u2_nongrowing_source s h⟩)))
  · rcases fixed_u3_nongrowing_source s h with h0 | h1
    · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,h0⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl,rfl,h1⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl,rfl,fixed_u4_nongrowing_source s h⟩)))))

#print axioms five_family_fixed_s_nongrowing_sources
#print axioms five_family_fixed_r_nongrowing_sources
#print axioms five_family_fixed_t_nongrowing_sources
#print axioms five_family_fixed_u_nongrowing_sources

end Actual196TwoFourteenOuterOneZero
