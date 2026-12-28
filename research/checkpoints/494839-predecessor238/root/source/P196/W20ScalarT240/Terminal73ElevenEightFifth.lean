import P196.W20ScalarT240.Terminal73ElevenOneCutFifthAlgebra
import P196.W20ScalarT240.Terminal73WholeSuffixDefs

/-! Sharp fifth tuples for the surviving fourth8 arm.
The stronger late return excludes the previous row76 fifth values2 and11. -/
namespace W20ScalarT240.Terminal73ElevenEightFifth
open Terminal73WholeSuffix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def SharpProfile (a h b k c w t : Nat) : Prop :=
  (a=4 ∧ h=0 ∧ b=8 ∧ k=0 ∧ c=16 ∧ w=0 ∧ t=13) ∨
  (a=5 ∧ h=1 ∧ b=11 ∧ k=1 ∧ c=10 ∧ w=0 ∧ t=1) ∨
  (a=6 ∧ h=0 ∧ b=12 ∧ k=1 ∧ c=11 ∧ w=0 ∧ t=3) ∨
  (a=6 ∧ h=0 ∧ b=12 ∧ k=1 ∧ c=11 ∧ w=1 ∧ t=4) ∨
  (a=7 ∧ h=1 ∧ b=15 ∧ k=1 ∧ c=14 ∧ w=1 ∧ t=10) ∨
  (a=8 ∧ h=0 ∧ b=16 ∧ k=1 ∧ c=15 ∧ w=1 ∧ t=12) ∨
  (a=8 ∧ h=1 ∧ b=17 ∧ k=1 ∧ c=16 ∧ w=0 ∧ t=13)

theorem eight_fifth_arithmetic (a h b k c w t : Nat)
    (alo : 4≤a) (ahi : a≤8) (hb : h≤1) (kb : k≤1) (wb : w≤1)
    (eb : b=a%10+(a+h)%10)
    (fp : Terminal73ElevenOneCutFifth.FifthProfile b k c w t)
    (late : t=1 ∨ t=3 ∨ t=4 ∨ t=10 ∨ t=12 ∨ t=13) :
    SharpProfile a h b k c w t := by
  have linear : b=2*a+h := by omega
  clear eb
  unfold Terminal73ElevenOneCutFifth.FifthProfile at fp
  unfold SharpProfile
  rcases fp with p2 | p3 | p6 | p7 | p8
  · have k1 : k=1 := by omega
    have b11 : b=11 := by omega
    have a5 : a=5 := by omega
    have h1 : h=1 := by omega
    have w0 : w=0 := by omega
    exact Or.inr (Or.inl ⟨a5,h1,b11,k1,p2.2.1,w0,by omega⟩)
  · have k1 : k=1 := by omega
    have b12 : b=12 := by omega
    have a6 : a=6 := by omega
    have h0 : h=0 := by omega
    have ws : w=0 ∨ w=1 := by omega
    rcases ws with w0 | w1
    · exact Or.inr (Or.inr (Or.inl ⟨a6,h0,b12,k1,p3.2.1,w0,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a6,h0,b12,k1,p3.2.1,w1,by omega⟩)))
  · have k1 : k=1 := by omega
    have b15 : b=15 := by omega
    have a7 : a=7 := by omega
    have h1 : h=1 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨a7,h1,b15,k1,p6.2.1,p6.2.2.1,p6.2.2.2⟩))))
  · have k1 : k=1 := by omega
    have b16 : b=16 := by omega
    have a8 : a=8 := by omega
    have h0 : h=0 := by omega
    have w1 : w=1 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨a8,h0,b16,k1,p7.2.1,w1,by omega⟩)))))
  · have ks : k=0 ∨ k=1 := by omega
    rcases ks with k0 | k1
    · have b8 : b=8 := by omega
      have a4 : a=4 := by omega
      have h0 : h=0 := by omega
      exact Or.inl ⟨a4,h0,b8,k0,p8.2.1,p8.2.2.1,p8.2.2.2⟩
    · have b17 : b=17 := by omega
      have a8 : a=8 := by omega
      have h1 : h=1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨a8,h1,b17,k1,p8.2.1,p8.2.2.1,p8.2.2.2⟩)))))

private theorem eight_forward (l : Nat) (hl : l≤1) : (8+l)/10=0 := by omega

theorem run_eight_fifth_sharp
    (base width : Nat) (A B C D : List Nat) (s : Nat → State)
    (hr : Run base width A B C D s) (hw : 5≤width)
    (four : A.getD 3 0=8)
    (alo : 4≤A.getD 4 0) (ahi : A.getD 4 0≤8)
    (fp : Terminal73ElevenOneCutFifth.FifthProfile
      (B.getD 4 0) (s 4).hiB (C.getD 4 0) (s 5).hiC (D.getD 4 0))
    (late : D.getD 4 0=1 ∨ D.getD 4 0=3 ∨ D.getD 4 0=4 ∨
      D.getD 4 0=10 ∨ D.getD 4 0=12 ∨ D.getD 4 0=13) :
    SharpProfile (A.getD 4 0) (s 5).hiA (B.getD 4 0)
      (s 4).hiB (C.getD 4 0) (s 5).hiC (D.getD 4 0) := by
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
  have lowA4 : (s 4).loA=0 := by
    rw [four] at la3
    exact la3.trans (eight_forward (s 3).loA bd3.1)
  have eb : B.getD 4 0=A.getD 4 0%10+
      (A.getD 4 0+(s 5).hiA)%10 := by
    simpa only [lowA4,Nat.add_zero] using ab4
  exact eight_fifth_arithmetic (A.getD 4 0) (s 5).hiA (B.getD 4 0)
    (s 4).hiB (C.getD 4 0) (s 5).hiC (D.getD 4 0)
    alo ahi bd5.2.1 bd4.2.2.2.1 bd5.2.2.2.2.2.1 eb fp late

#print axioms eight_fifth_arithmetic
#print axioms run_eight_fifth_sharp
end W20ScalarT240.Terminal73ElevenEightFifth
