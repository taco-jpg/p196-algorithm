import P196.W20ScalarT240.Terminal73ThirdReturnAlgebra
import P196.W20ScalarT240.Terminal73WholeSuffixDefs

/-! The actual third-column arithmetic of one complete outgoing run. All
coefficients and reverse carries retain the same rows and trace. -/
namespace W20ScalarT240.Terminal73ThirdReturn
open Terminal73WholeSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i < n) :
    (q.take n).getD i 0 = q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]

private theorem pair_cells (q : List Nat) (a b : Nat)
    (h : q.take 2 = [a,b]) :
    q.getD 0 0 = a ∧ q.getD 1 0 = b := by
  have h0 : (q.take 2).getD 0 0 = a :=
    congrArg (fun p : List Nat => p.getD 0 0) h
  have h1 : (q.take 2).getD 1 0 = b :=
    congrArg (fun p : List Nat => p.getD 1 0) h
  rw [take_getD q 2 0 (by decide)] at h0
  rw [take_getD q 2 1 (by decide)] at h1
  exact ⟨h0,h1⟩

theorem run_third_equations (base width : Nat) (A B C D : List Nat)
    (s : Nat → State) (hr : Run base width A B C D s) :
    Equations (A.getD 2 0) (B.getD 2 0) (C.getD 2 0) (D.getD 2 0)
      (s 3).hiA (s 3).hiB (s 3).hiC := by
  rcases hr with ⟨hw,_lenA,_lenB,_lenC,_lenD,prefixes,
    _tails,_initial,_terminal,bounded,columns⟩
  rcases prefixes with ⟨pa,lower,upper,pb,pc,pd⟩
  rw [take_getD A 3 2 (by decide)] at lower upper
  have aa := pair_cells A 11 12 pa
  have cc := pair_cells C 10 10 pc
  have dd := pair_cells D 1 2 pd
  have a0 : A.getD 0 0 = 11 := aa.1
  have a1 : A.getD 1 0 = 12 := aa.2
  have c0 : C.getD 0 0 = 10 := cc.1
  have c1 : C.getD 1 0 = 10 := cc.2
  have d1 : D.getD 1 0 = 2 := dd.2
  have b0 : B.getD 0 0 = 4 := by
    rcases pb with p6 | p15
    · exact (pair_cells B 4 6 p6).1
    · exact (pair_cells B 4 15 p15).1
  have normalizedColumn0 : Column (s 0) (s 1)
      (A.getD 0 0) (B.getD 0 0) (C.getD 0 0) (D.getD 0 0) :=
    columns 0 (by omega)
  rcases normalizedColumn0 with
    ⟨bound0,_bound1,_a0,_b0,_c0,_d0,
      la0,_ha0,_ab0,lb0,_hb0,_bc0,lc0,_hc0,_cd0,_ld0,_hd0,_prev1⟩
  have normalizedColumn1 : Column (s 1) (s 2)
      (A.getD 1 0) (B.getD 1 0) (C.getD 1 0) (D.getD 1 0) :=
    columns 1 (by omega)
  rcases normalizedColumn1 with
    ⟨_bound1',bound2,_a1,_b1,_c1,_d1,
      la1,_ha1,ab1,lb1,_hb1,_bc1,lc1,_hc1,cd1,_ld1,_hd1,prev2⟩
  have normalizedColumn2 : Column (s 2) (s 3)
      (A.getD 2 0) (B.getD 2 0) (C.getD 2 0) (D.getD 2 0) :=
    columns 2 (by omega)
  rcases normalizedColumn2 with
    ⟨_bound2',bound3,_a2,_b2,_c2,_d2,
      _la2,ha2,ab2,_lb2,hb2,bc2,_lc2,hc2,cd2,_ld2,_hd2,_prev3⟩
  have lowA0 : (s 0).loA ≤ 1 := bound0.1
  have lowB0 : (s 0).loB ≤ 1 := bound0.2.2.1
  have lowC0 : (s 0).loC ≤ 1 := bound0.2.2.2.2.1
  have highB2 : (s 2).hiB ≤ 1 := bound2.2.2.2.1
  have highC2 : (s 2).hiC ≤ 1 := bound2.2.2.2.2.2.1
  have hu : (s 3).hiA ≤ 1 := bound3.2.1
  have hv : (s 3).hiB ≤ 1 := bound3.2.2.2.1
  have hw' : (s 3).hiC ≤ 1 := bound3.2.2.2.2.2.1
  have lowA1 : (s 1).loA = 1 := by omega
  have lowB1 : (s 1).loB = 0 := by omega
  have lowC1 : (s 1).loC = 1 := by omega
  have lowA2 : (s 2).loA = 1 := by omega
  have lowC2 : (s 2).loC = 1 := by omega
  have inletA2 : (s 2).hiA = 1 := by omega
  have b1 : B.getD 1 0 = 6 := by omega
  have lowB2 : (s 2).loB = 0 := by omega
  have inletC2 : (s 2).hiC = 1 := by omega
  have delayed2 : (s 2).prevB = 6+(s 2).hiB := by omega
  have eqB : B.getD 2 0+19 = 2*A.getD 2 0+(s 3).hiA := by omega
  have eqC : C.getD 2 0 =
      (B.getD 2 0)%10+6+(B.getD 2 0+(s 3).hiB)/10 := by omega
  unfold Equations
  exact ⟨hu,hv,hw',eqB,eqC,by omega,by simpa only [lowC2] using cd2⟩

/-- The third13 profile gives a fourth coefficient disjoint from the
phase76-third7 return filter. This uses the actual delayed high digit. -/
theorem run_thirteen_fourth (base width : Nat) (A B C D : List Nat)
    (s : Nat → State) (hr : Run base width A B C D s)
    (hw : 4 ≤ width) (hz : A.getD 2 0 = 13)
    (hu : (s 3).hiA = 0) (hwc : (s 3).hiC = 0) :
    D.getD 3 0 = 9 ∨ 15 ≤ D.getD 3 0 := by
  have heq := run_third_equations base width A B C D s hr
  rcases heq with ⟨_hu,hv,_hw,eqB,eqC,_head,_dt⟩
  have b2 : B.getD 2 0 = 7 := by omega
  have c2 : C.getD 2 0 = 13 := by omega
  rcases hr with ⟨_width,_lenA,_lenB,_lenC,_lenD,_prefixes,
    _tails,_initial,_terminal,_bounded,columns⟩
  have normalizedColumn2 : Column (s 2) (s 3)
      (A.getD 2 0) (B.getD 2 0) (C.getD 2 0) (D.getD 2 0) :=
    columns 2 (by omega)
  rcases normalizedColumn2 with
    ⟨bound2,_bound3,_a2,_b2,_c2,_d2,
      _la2,_ha2,_ab2,_lb2,_hb2,_bc2,lc2,_hc2,_cd2,_ld2,_hd2,prev3⟩
  have normalizedColumn3 : Column (s 3) (s 4)
      (A.getD 3 0) (B.getD 3 0) (C.getD 3 0) (D.getD 3 0) :=
    columns 3 (by omega)
  rcases normalizedColumn3 with
    ⟨_bound3',bound4,_a3,_b3,_c3,_d3,
      _la3,_ha3,_ab3,_lb3,_hb3,bc3,_lc3,hc3,cd3,_ld3,_hd3,_prev4⟩
  have lowC2 : (s 2).loC ≤ 1 := bound2.2.2.2.2.1
  have highC4 : (s 4).hiC ≤ 1 := bound4.2.2.2.2.2.1
  have lowC3 : (s 3).loC = 1 := by omega
  have previous : 7 ≤ (s 3).prevB := by omega
  have lower : 7 ≤ C.getD 3 0 := by omega
  have upper : C.getD 3 0+(s 4).hiC ≤ 9 := by omega
  omega

#print axioms run_third_equations
#print axioms run_thirteen_fourth
end W20ScalarT240.Terminal73ThirdReturn
