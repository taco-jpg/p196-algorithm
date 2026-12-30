import P196.W20ScalarT240.Terminal73ElevenOneCutFifthAlgebra
import P196.W20ScalarT240.Terminal73WholeSuffixDefs

/-! The outgoing fourth8/fifth4 arm has sixth coefficient at most8. -/
namespace W20ScalarT240.Terminal73ElevenEightFourOutgoing
open Terminal73WholeSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem four_fifth_selection (h b k c w t : Nat)
    (hb : h≤1) (kb : k≤1) (eb : b=4%10+(4+h)%10)
    (fp : Terminal73ElevenOneCutFifth.FifthProfile b k c w t) :
    b=8 ∧ h=0 ∧ c=16 ∧ w=0 := by
  have linear : b=8+h := by omega
  clear eb
  unfold Terminal73ElevenOneCutFifth.FifthProfile at fp
  rcases fp with p2 | p3 | p6 | p7 | p8 <;> omega

private theorem digit_forward (a l : Nat) (ha : a=4 ∨ a=8) (hl : l≤1) :
    (a+l)/10=0 := by omega

theorem run_eight_four_selection
    (base width : Nat) (A B C D : List Nat) (s : Nat → State)
    (hr : Run base width A B C D s) (hw : 5≤width)
    (four : A.getD 3 0=8) (five : A.getD 4 0=4)
    (fp : Terminal73ElevenOneCutFifth.FifthProfile
      (B.getD 4 0) (s 4).hiB (C.getD 4 0) (s 5).hiC (D.getD 4 0)) :
    B.getD 4 0=8 ∧ (s 5).hiA=0 ∧ (s 5).hiC=0 := by
  have columns := hr.2.2.2.2.2.2.2.2.2.2
  have col3 : Column (s 3) (s 4)
      (A.getD 3 0) (B.getD 3 0) (C.getD 3 0) (D.getD 3 0) :=
    columns 3 (Nat.lt_of_lt_of_le (by decide : 3<5) hw)
  have col4 : Column (s 4) (s 5)
      (A.getD 4 0) (B.getD 4 0) (C.getD 4 0) (D.getD 4 0) :=
    columns 4 (Nat.lt_of_lt_of_le (by decide : 4<5) hw)
  rcases col3 with ⟨bd3,bd4,_a3,_b3,_c3,_d3,
    la3,_ha3,_ab3,_lb3,_hb3,_bc3,_lc3,_hc3,_cd3,_ld3,_hd3,_prev4⟩
  rcases col4 with ⟨_bd4,bd5,_a4,_b4,_c4,_d4,
    _la4,_ha4,ab4,_lb4,_hb4,_bc4,_lc4,_hc4,_cd4,_ld4,_hd4,_prev5⟩
  have lowA4 : (s 4).loA=0 :=
    la3.trans (digit_forward (A.getD 3 0) (s 3).loA (Or.inr four) bd3.1)
  have eb : B.getD 4 0=4%10+(4+(s 5).hiA)%10 := by
    simpa only [lowA4,five,Nat.add_zero] using ab4
  have p := four_fifth_selection (s 5).hiA (B.getD 4 0) (s 4).hiB
    (C.getD 4 0) (s 5).hiC (D.getD 4 0) bd5.2.1 bd4.2.2.2.1 eb fp
  exact ⟨p.1,p.2.1,p.2.2.2⟩

theorem four_fifth_sixth_arithmetic (a h b k j c w : Nat)
    (hb : h≤1) (jb : j≤1) (wb : w≤1)
    (ha : (a+h)/10=0) (eb : b=a%10+(a+h)%10)
    (hk : k=(b+j)/10) (ec : c=b%10+(8+k)%10)
    (hc : (c+w)/10=0) : a≤8 := by
  have bound : a≤9 := by omega
  by_cases hn : a≤8
  · exact hn
  · have a9 : a=9 := by omega
    have h0 : h=0 := by omega
    have b18 : b=18 := by omega
    have k1 : k=1 := by omega
    have c17 : c=17 := by omega
    omega

theorem run_eight_four_sixth_upper
    (base width : Nat) (A B C D : List Nat) (s : Nat → State)
    (hr : Run base width A B C D s) (hw : 6≤width)
    (fiveA : A.getD 4 0=4) (fiveB : B.getD 4 0=8)
    (ha5 : (s 5).hiA=0) (hc5 : (s 5).hiC=0) :
    A.getD 5 0≤8 := by
  have columns := hr.2.2.2.2.2.2.2.2.2.2
  have col4 : Column (s 4) (s 5)
      (A.getD 4 0) (B.getD 4 0) (C.getD 4 0) (D.getD 4 0) :=
    columns 4 (Nat.lt_of_lt_of_le (by decide : 4<6) hw)
  have col5 : Column (s 5) (s 6)
      (A.getD 5 0) (B.getD 5 0) (C.getD 5 0) (D.getD 5 0) :=
    columns 5 (Nat.lt_of_lt_of_le (by decide : 5<6) hw)
  rcases col4 with ⟨bd4,_bd5,_a4,_b4,_c4,_d4,
    la4,_ha4,_ab4,lb4,_hb4,_bc4,_lc4,_hc4,_cd4,_ld4,_hd4,prev5⟩
  rcases col5 with ⟨_bd5,bd6,_a5,_b5,_c5,_d5,
    _la5,ha6,ab5,_lb5,hb6,bc5,_lc5,hc6,_cd5,_ld5,_hd5,_prev6⟩
  have lowA5 : (s 5).loA=0 :=
    la4.trans (digit_forward (A.getD 4 0) (s 4).loA (Or.inl fiveA) bd4.1)
  have lowB5 : (s 5).loB=0 :=
    lb4.trans (digit_forward (B.getD 4 0) (s 4).loB (Or.inr fiveB) bd4.2.2.1)
  have eb : B.getD 5 0=A.getD 5 0%10+
      (A.getD 5 0+(s 6).hiA)%10 := by
    simpa only [lowA5,Nat.add_zero] using ab5
  have ec : C.getD 5 0=B.getD 5 0%10+(8+(s 5).hiB)%10 := by
    simpa only [lowB5,Nat.add_zero,prev5,fiveB] using bc5
  exact four_fifth_sixth_arithmetic (A.getD 5 0) (s 6).hiA
    (B.getD 5 0) (s 5).hiB (s 6).hiB (C.getD 5 0) (s 6).hiC
    bd6.2.1 bd6.2.2.2.1 bd6.2.2.2.2.2.1
    (ha6.symm.trans ha5) eb hb6 ec (hc6.symm.trans hc5)

#print axioms four_fifth_selection
#print axioms run_eight_four_selection
#print axioms four_fifth_sixth_arithmetic
#print axioms run_eight_four_sixth_upper
end W20ScalarT240.Terminal73ElevenEightFourOutgoing
