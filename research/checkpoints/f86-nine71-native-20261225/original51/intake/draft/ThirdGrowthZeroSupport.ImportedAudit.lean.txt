import ThirdGrowthZeroSupport

open ThirdGrowthZeroSupport

set_option autoImplicit false
set_option Elab.async false

example (i : Fin 5) (x y : Fin 19) (a b c : Fin 2) :
    checkModel i.val x.val y.val a.val b.val c.val = true :=
  ThirdGrowthZeroSupport.finite_certificate i x y a b c

example
    (i : Fin 5) (x y : Fin 19) (a b c : Fin 2)
    (h0 : (model i.val x.val y.val a.val b.val c.val).c0 = 1)
    (h1 : (model i.val x.val y.val a.val b.val c.val).c1 = 7)
    (h2 : (model i.val x.val y.val a.val b.val c.val).c2 = 15)
    (h3 : (model i.val x.val y.val a.val b.val c.val).c3 = 10)
    (h4 : (model i.val x.val y.val a.val b.val c.val).c4 = 9)
    (h5 : (model i.val x.val y.val a.val b.val c.val).c5 = 9)
    (h6 : (model i.val x.val y.val a.val b.val c.val).c6 = 0) :
    (model i.val x.val y.val a.val b.val c.val).c7 = 9 ∨
    (model i.val x.val y.val a.val b.val c.val).c7 = 17 ∨
    (model i.val x.val y.val a.val b.val c.val).c7 = 18 :=
  ThirdGrowthZeroSupport.third_growth_zero_seventh i x y a b c h0 h1 h2 h3 h4 h5 h6

#print axioms ThirdGrowthZeroSupport.finite_certificate
#print axioms ThirdGrowthZeroSupport.third_growth_zero_seventh
