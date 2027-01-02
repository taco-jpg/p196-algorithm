import Lean
import P196.CapActualOriginalSeventeenNineSeedScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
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
    (s22=13 ∧ s23=4) ∨ (s22=16 ∧ 10≤s23 ∧ s23≤11) :=
  CapActualOriginalSeventeenNineSeedScalar.seventeen_nine_scalar_rows
    c24 c23r c24r c25r b22 b23 b24 b23r
    b24r b25r d22 d23 d23r d24r r22 r23
    r22r r23r r24r r23l s22 s23 hc24 hc24r
    hc25r hc23eq hc24eq hb22 hb23 hb24 hb24r hb25r
    hb23eq hb24eq hd22 hd23 hd24r hd23eq hr22 hr23
    hr23r hr24r hr22eq hr23eq hr23l hs22 hs23

#check @CapActualOriginalSeventeenNineSeedScalar.seventeen_nine_scalar_rows
#print axioms CapActualOriginalSeventeenNineSeedScalar.seventeen_nine_scalar_rows
