import P196.W20ScalarT240.Terminal73ElevenOneCutFifthAlgebra
import P196.W20ScalarT240.Terminal73ElevenFourthAlgebra
import P196.W20ScalarT240.Terminal73WholeSuffixDefs

/-! A shared fifth-column consequence for the two one-cut fourth profiles. -/
namespace W20ScalarT240.Terminal73ElevenOneCutFifth
open Terminal73WholeSuffix Terminal73ElevenBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem selected_profile (y h b v k c w t : Nat)
    (four : y=3 ∨ y=8)
    (fp : FourthProfile y h b v k c w t) :
    (b=8 ∨ b=17) ∧ c=11 ∧ (y=3 → h=1) ∧ (y=8 → h=0) := by
  unfold FourthProfile at fp
  omega

private theorem small_forward (a l : Nat) (ha : a=3 ∨ a=8) (hl : l≤1) :
    (a+l)/10=0 := by omega

private theorem eleven_forward (l : Nat) (hl : l≤1) : (11+l)/10=1 := by omega

private theorem delayed_fourth (b l k : Nat)
    (hb : b=8 ∨ b=17) (hl : l≤1) (hk : k≤1) :
    (b+k)%10+(b+l)/10=8+k := by
  rcases hb with b8 | b17 <;> omega

private theorem fifth_c_band (b k c w t : Nat) (hp : FifthProfile b k c w t) :
    10≤c ∧ c≤16 := by
  unfold FifthProfile at hp
  omega

private theorem c_next_forward (c : Nat) (hl : 10≤c) (hu : c≤16) :
    (c+1)/10=1 := by omega

private theorem three_next_forward (a : Nat) (hl : 11≤a) (hu : a≤18) :
    a/10=1 := by omega

private theorem eight_next_forward (a : Nat)
    (ha : a=1 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8) :
    a/10=0 := by omega

theorem run_three_eight_fifth
    (base width : Nat) (A B C D : List Nat) (s : Nat → State)
    (hr : Run base width A B C D s) (hw : 5≤width)
    (four : A.getD 3 0=3 ∨ A.getD 3 0=8)
    (fp : FourthProfile (A.getD 3 0) (s 4).hiA (B.getD 3 0)
      (s 3).hiB (s 4).hiB (C.getD 3 0) (s 4).hiC (D.getD 3 0))
    (hcut : (s 4).hiC=1)
    (late : D.getD 4 0=1 ∨ D.getD 4 0=2 ∨ D.getD 4 0=3 ∨
      D.getD 4 0=4 ∨ D.getD 4 0=10 ∨ D.getD 4 0=11 ∨
      D.getD 4 0=12 ∨ D.getD 4 0=13) :
    FifthProfile (B.getD 4 0) (s 4).hiB (C.getD 4 0) (s 5).hiC (D.getD 4 0) ∧
    (s 5).loB=(s 4).hiB ∧ (s 5).loC=1 ∧
    (A.getD 3 0=3 → 11≤A.getD 4 0 ∧ A.getD 4 0≤18 ∧
      A.getD 4 0≠12 ∧ (s 5).loA=1) ∧
    (A.getD 3 0=8 →
      (A.getD 4 0=1 ∨ A.getD 4 0=3 ∨ A.getD 4 0=4 ∨
       A.getD 4 0=5 ∨ A.getD 4 0=6 ∨ A.getD 4 0=7 ∨ A.getD 4 0=8) ∧
      (s 5).loA=0) := by
  have details := selected_profile (A.getD 3 0) (s 4).hiA
    (B.getD 3 0) (s 3).hiB (s 4).hiB (C.getD 3 0) (s 4).hiC (D.getD 3 0) four fp
  have b3 := details.1
  have c3 := details.2.1
  have h3 := details.2.2.1
  have h8 := details.2.2.2
  clear fp details
  have columns := hr.2.2.2.2.2.2.2.2.2.2
  have col3 : Column (s 3) (s 4)
      (A.getD 3 0) (B.getD 3 0) (C.getD 3 0) (D.getD 3 0) :=
    columns 3 (Nat.lt_of_lt_of_le (by decide : 3<5) hw)
  have col4 : Column (s 4) (s 5)
      (A.getD 4 0) (B.getD 4 0) (C.getD 4 0) (D.getD 4 0) :=
    columns 4 (Nat.lt_of_lt_of_le (by decide : 4<5) hw)
  rcases col3 with ⟨bd3,bd4,_a3,_b3,_c3,_d3,
    la3,_ha3,_ab3,lb3,_hb3,_bc3,lc3,_hc3,_cd3,_ld3,_hd3,prev4⟩
  rcases col4 with ⟨_bd4,bd5,a4b,b4b,c4b,_d4,
    la4,ha4,ab4,lb4,hb4,bc4,lc4,hc4,cd4,_ld4,_hd4,_prev5⟩
  have la3b : (s 3).loA≤1 := bd3.1
  have lb3b : (s 3).loB≤1 := bd3.2.2.1
  have lc3b : (s 3).loC≤1 := bd3.2.2.2.2.1
  have lb4b : (s 4).loB≤1 := bd4.2.2.1
  have hb4b : (s 4).hiB≤1 := bd4.2.2.2.1
  have ha5b : (s 5).hiA≤1 := bd5.2.1
  have hb5b : (s 5).hiB≤1 := bd5.2.2.2.1
  have hc5b : (s 5).hiC≤1 := bd5.2.2.2.2.2.1
  have lowA4 : (s 4).loA=0 :=
    la3.trans (small_forward (A.getD 3 0) (s 3).loA four la3b)
  have lowC4 : (s 4).loC=1 := by
    rw [c3] at lc3
    exact lc3.trans (eleven_forward (s 3).loC lc3b)
  have previous4 : (s 4).prevB+(s 4).loB=8+(s 4).hiB := by
    rw [prev4,lb3]
    exact delayed_fourth (B.getD 3 0) (s 3).loB (s 4).hiB b3 lb3b hb4b
  have eB : B.getD 4 0=A.getD 4 0%10+
      (A.getD 4 0+(s 5).hiA)%10 := by
    simpa only [lowA4,Nat.add_zero] using ab4
  have eC : C.getD 4 0+(s 4).loB=
      (B.getD 4 0+(s 4).loB)%10+8+(s 4).hiB := by
    simp only [bc4,Nat.add_assoc,previous4]
  have eH : (C.getD 4 0+(s 5).hiC)/10=1 := hc4.symm.trans hcut
  have eD : D.getD 4 0=(C.getD 4 0+1)%10+
      (C.getD 4 0+(s 5).hiC)%10 := by
    simpa only [lowC4] using cd4
  have raw := one_cut_fifth_arithmetic (B.getD 4 0) (s 4).loB
    (s 4).hiB (s 5).hiB (C.getD 4 0) (s 5).hiC (D.getD 4 0)
    b4b lb4b hb4b hb5b c4b hc5b hb4 eC eH eD late
  have cband := fifth_c_band (B.getD 4 0) (s 4).hiB
    (C.getD 4 0) (s 5).hiC (D.getD 4 0) raw.1
  refine ⟨raw.1,lb4.trans raw.2,?_,?_,?_⟩
  · rw [lowC4] at lc4
    exact lc4.trans (c_next_forward (C.getD 4 0) cband.1 cband.2)
  · intro y3
    have input := three_input_cover (A.getD 4 0) (s 5).hiA
      (B.getD 4 0) (s 4).hiB (C.getD 4 0) (s 5).hiC (D.getD 4 0)
      a4b ha5b hb4b (ha4.symm.trans (h3 y3)) eB raw.1
    refine ⟨input.1,input.2.1,input.2.2,?_⟩
    rw [lowA4,Nat.add_zero] at la4
    exact la4.trans (three_next_forward (A.getD 4 0) input.1 input.2.1)
  · intro y8
    have input := eight_input_cover (A.getD 4 0) (s 5).hiA
      (B.getD 4 0) (s 4).hiB (C.getD 4 0) (s 5).hiC (D.getD 4 0)
      ha5b hb4b (ha4.symm.trans (h8 y8)) eB raw.1
    refine ⟨input,?_⟩
    rw [lowA4,Nat.add_zero] at la4
    exact la4.trans (eight_next_forward (A.getD 4 0) input)

#print axioms run_three_eight_fifth
end W20ScalarT240.Terminal73ElevenOneCutFifth
