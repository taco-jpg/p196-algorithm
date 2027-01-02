import Lean

/-! Opaque scalar stages for the SAME seventeen/nine right boundary.
Each arithmetic proof has only its local numerical ports and equations. -/
namespace CapActualOriginalSeventeenNineSeedScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem c_stage
    (c u v w b22 b23 b24 : Nat)
    (hc : c≤9) (hv : v<2) (hw : w<2)
    (hu : u=(9+v)/10) (hvr : v=(c+w)/10)
    (hb22 : b22=(17+1)%10+(17+u)%10)
    (hb23 : b23=(9+1)%10+(9+v)%10)
    (hb24 : b24=(c+1)%10+(c+w)%10) :
    (b22=15 ∧ b23=9) ∨ (b22=16 ∧ b23=0 ∧ b24=0) := by
  have huv : u=v := by omega
  rcases (show v=0 ∨ v=1 by omega) with hv0 | hv1
  · exact Or.inl ⟨by omega,by omega⟩
  · have hc9 : c=9 := by omega
    have hw1 : w=1 := by omega
    exact Or.inr ⟨by omega,by omega,by omega⟩

private theorem b_low_stage
    (u v d22 d23 : Nat)
    (hv : v<2) (hu : u=(9+v)/10)
    (hd22 : d22=(15+1)%10+(15+u)%10)
    (hd23 : d23=(9+1)%10+(9+v)%10) :
    (d22=11 ∧ d23=9) ∨ (d22=12 ∧ d23=0) := by
  have huv : u=v := by omega
  rcases (show v=0 ∨ v=1 by omega) with hv0 | hv1
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

private theorem b_high_stage
    (u v w d22 d23 : Nat)
    (hw : w<2) (hv : v=(0+w)/10) (hu : u=(0+v)/10)
    (hd22 : d22=(16+1)%10+(16+u)%10)
    (hd23 : d23=(0+1)%10+(0+v)%10) :
    d22=13 ∧ d23=1 := by
  have hv0 : v=0 := by omega
  have hu0 : u=0 := by omega
  constructor <;> omega

private theorem d_nine_stage
    (u v r22 r23 : Nat)
    (hv : v<2) (hu : u=(9+v)/10)
    (hr22 : r22=(11+1)%10+(11+u)%10)
    (hr23 : r23=(9+1)%10+(9+v)%10) :
    (r22=3 ∧ r23=9) ∨ (r22=4 ∧ r23=0) := by
  have huv : u=v := by omega
  rcases (show v=0 ∨ v=1 by omega) with hv0 | hv1
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

private theorem d_zero_stage
    (u v r22 r23 : Nat)
    (hv : v<2) (hu : u=(0+v)/10)
    (hr22 : r22=(12+1)%10+(12+u)%10)
    (hr23 : r23=(0+1)%10+(0+v)%10) :
    r22=5 ∧ 1≤r23 ∧ r23≤2 := by
  have hu0 : u=0 := by omega
  exact ⟨by omega,by omega,by omega⟩

private theorem d_one_stage
    (u v r22 r23 : Nat)
    (hv : v<2) (hu : u=(1+v)/10)
    (hr22 : r22=(13+1)%10+(13+u)%10)
    (hr23 : r23=(1+1)%10+(1+v)%10) :
    r22=7 ∧ 3≤r23 ∧ r23≤4 := by
  have hu0 : u=0 := by omega
  exact ⟨by omega,by omega,by omega⟩

private theorem growing_projection
    (x y a b l s22 s23 : Nat)
    (hxhi : x≤7) (hy : y≤9) (hb : b<2)
    (ha : a=(x+b)/10) (hl : l=(x+1)/10)
    (hs22 : s22=(x+1)%10+(18+a)%10)
    (hs23 : s23=(y+l)%10+(x+b)%10) :
    s22=x+9 ∧ s23=y+x+b := by
  have ha0 : a=0 := by omega
  have hl0 : l=0 := by omega
  rw [ha0] at hs22
  rw [hl0] at hs23
  constructor <;> omega

private theorem growing_rows
    (r22 r23 a b c l s22 s23 : Nat)
    (hrows :
      (r22=5 ∧ 1≤r23 ∧ r23≤2) ∨ (r22=3 ∧ r23=9) ∨
      (r22=4 ∧ r23=0) ∨ (r22=7 ∧ 3≤r23 ∧ r23≤4))
    (hb : b<2) (hc : c<2)
    (ha : a=(r22+b)/10) (hbr : b=(r23+c)/10)
    (hl : l=(r22+1)/10)
    (hs22 : s22=(r22+1)%10+(18+a)%10)
    (hs23 : s23=(r23+l)%10+(r22+b)%10) :
    (s22=14 ∧ 6≤s23 ∧ s23≤7) ∨
    (s22=12 ∧ 12≤s23 ∧ s23≤13) ∨
    (s22=13 ∧ s23=4) ∨ (s22=16 ∧ 10≤s23 ∧ s23≤11) := by
  rcases hrows with h5 | h3 | h4 | h7
  · have hp := growing_projection r22 r23 a b l s22 s23
      (by omega) (by omega) hb ha hl hs22 hs23
    have hb0 : b=0 := by omega
    exact Or.inl ⟨by omega,by omega,by omega⟩
  · have hp := growing_projection r22 r23 a b l s22 s23
      (by omega) (by omega) hb ha hl hs22 hs23
    exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  · have hp := growing_projection r22 r23 a b l s22 s23
      (by omega) (by omega) hb ha hl hs22 hs23
    have hb0 : b=0 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))
  · have hp := growing_projection r22 r23 a b l s22 s23
      (by omega) (by omega) hb ha hl hs22 hs23
    have hb0 : b=0 := by omega
    exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega⟩))

theorem seventeen_nine_scalar_rows
    (c24 c23r c24r c25r b22 b23 b24 b23r b24r b25r
      d22 d23 d23r d24r r22 r23 r22r r23r r24r r23l s22 s23 : Nat)
    (hc24 : c24≤9) (hc24r : c24r<2) (hc25r : c25r<2)
    (hc23eq : c23r=(9+c24r)/10)
    (hc24eq : c24r=(c24+c25r)/10)
    (hb22 : b22=(17+1)%10+(17+c23r)%10)
    (hb23 : b23=(9+1)%10+(9+c24r)%10)
    (hb24 : b24=(c24+1)%10+(c24+c25r)%10)
    (hb24r : b24r<2) (hb25r : b25r<2)
    (hb23eq : b23r=(b23+b24r)/10)
    (hb24eq : b24r=(b24+b25r)/10)
    (hd22 : d22=(b22+1)%10+(b22+b23r)%10)
    (hd23 : d23=(b23+1)%10+(b23+b24r)%10)
    (hd24r : d24r<2) (hd23eq : d23r=(d23+d24r)/10)
    (hr22 : r22=(d22+1)%10+(d22+d23r)%10)
    (hr23 : r23=(d23+1)%10+(d23+d24r)%10)
    (hr23r : r23r<2) (hr24r : r24r<2)
    (hr22eq : r22r=(r22+r23r)/10)
    (hr23eq : r23r=(r23+r24r)/10)
    (hr23l : r23l=(r22+1)/10)
    (hs22 : s22=(r22+1)%10+(18+r22r)%10)
    (hs23 : s23=(r23+r23l)%10+(r22+r23r)%10) :
    (s22=14 ∧ 6≤s23 ∧ s23≤7) ∨
    (s22=12 ∧ 12≤s23 ∧ s23≤13) ∨
    (s22=13 ∧ s23=4) ∨ (s22=16 ∧ 10≤s23 ∧ s23≤11) := by
  have hrows :
      (r22=5 ∧ 1≤r23 ∧ r23≤2) ∨ (r22=3 ∧ r23=9) ∨
      (r22=4 ∧ r23=0) ∨ (r22=7 ∧ 3≤r23 ∧ r23≤4) := by
    rcases c_stage c24 c23r c24r c25r b22 b23 b24
        hc24 hc24r hc25r hc23eq hc24eq hb22 hb23 hb24 with
      ⟨h15,h9⟩ | ⟨h16,h0,h240⟩
    · have hbrows := b_low_stage b23r b24r d22 d23 hb24r
        (by simpa only [h9] using hb23eq)
        (by simpa only [h15] using hd22)
        (by simpa only [h9] using hd23)
      rcases hbrows with ⟨h11,h9d⟩ | ⟨h12,h0d⟩
      · have hdrows := d_nine_stage d23r d24r r22 r23 hd24r
          (by simpa only [h9d] using hd23eq)
          (by simpa only [h11] using hr22)
          (by simpa only [h9d] using hr23)
        rcases hdrows with h3 | h4
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (Or.inl h4))
      · exact Or.inl (d_zero_stage d23r d24r r22 r23 hd24r
          (by simpa only [h0d] using hd23eq)
          (by simpa only [h12] using hr22)
          (by simpa only [h0d] using hr23))
    · have hdrows := b_high_stage b23r b24r b25r d22 d23 hb25r
        (by simpa only [h240] using hb24eq)
        (by simpa only [h0] using hb23eq)
        (by simpa only [h16] using hd22)
        (by simpa only [h0] using hd23)
      exact Or.inr (Or.inr (Or.inr
        (d_one_stage d23r d24r r22 r23 hd24r
          (by simpa only [hdrows.2] using hd23eq)
          (by simpa only [hdrows.1] using hr22)
          (by simpa only [hdrows.2] using hr23))))
  exact growing_rows r22 r23 r22r r23r r24r r23l s22 s23
    hrows hr23r hr24r hr22eq hr23eq hr23l hs22 hs23

#print axioms CapActualOriginalSeventeenNineSeedScalar.seventeen_nine_scalar_rows
end CapActualOriginalSeventeenNineSeedScalar
