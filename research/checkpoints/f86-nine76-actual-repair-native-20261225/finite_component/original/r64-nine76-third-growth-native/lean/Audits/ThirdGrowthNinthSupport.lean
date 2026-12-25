import ThirdGrowthNinthSupport
open ThirdGrowthZeroSupport ThirdGrowthNinthSupport
set_option autoImplicit false

example
    (F J K U : Nine) (i : Fin 5) (j : Fin 2)
    (a b c fa fb fc fd fe ff : Fin 2)
    (hFseed : F = thirdSeed i.val F.head.c6 F.head.c7 F.c8)
    (hJseed : J = grandSeed j.val J.head.c6 J.head.c7 J.c8)
    (hKseed : K = immediateSeed K.head.c6 K.head.c7 K.c8)
    (hFbounds : F.head.c6 < 19 ∧ F.head.c7 < 19 ∧ F.c8 < 19)
    (hJbounds : J.head.c6 < 19 ∧ J.head.c7 < 19 ∧ J.c8 < 19)
    (hKbounds : K.head.c6 < 19 ∧ K.head.c7 < 19 ∧ K.c8 < 19)
    (hUbound : U.c8 < 19)
    (hJ : J = gNine F a.val)
    (hK : K = gNine J b.val)
    (hU : U = gNine K c.val)
    (hprefix : U.head.c0 = 1 ∧ U.head.c1 = 7 ∧ U.head.c2 = 15 ∧
      U.head.c3 = 10 ∧ U.head.c4 = 9 ∧ U.head.c5 = 9)
    (hpair : (U.head.c6,U.head.c7) ∈ [(0,9),(0,17),(0,18),(1,5),(1,6),(4,4),(4,7),(4,8),(4,9),(8,8),(8,9),(8,14),(8,15),(8,16),(8,17),(9,9)])
    (hsmall : (futureModel U fa.val fb.val fc.val fd.val fe.val ff.val).head.c0 ≤ 9 ∧
      (futureModel U fa.val fb.val fc.val fd.val fe.val ff.val).head.c1 ≤ 9 ∧
      (futureModel U fa.val fb.val fc.val fd.val fe.val ff.val).head.c2 ≤ 9 ∧
      (futureModel U fa.val fb.val fc.val fd.val fe.val ff.val).head.c3 ≤ 9 ∧
      (futureModel U fa.val fb.val fc.val fd.val fe.val ff.val).head.c4 ≤ 9 ∧
      (futureModel U fa.val fb.val fc.val fd.val fe.val ff.val).head.c5 ≤ 9 ∧
      (futureModel U fa.val fb.val fc.val fd.val fe.val ff.val).head.c6 ≤ 9 ∧
      (futureModel U fa.val fb.val fc.val fd.val fe.val ff.val).head.c7 ≤ 9 ∧
      (futureModel U fa.val fb.val fc.val fd.val fe.val ff.val).c8 ≤ 9) :
    (U.head.c6,U.head.c7,U.c8) ∈ [(0,9,9),(0,9,12),(0,9,13),(0,9,14),(0,9,15),(0,9,16),(0,9,17),(0,17,9),(0,17,12),(0,17,13),(0,17,14),(0,17,15),(0,17,16),(0,17,17),(0,18,9),(0,18,10),(0,18,11),(0,18,14),(0,18,15),(0,18,16),(0,18,17),(0,18,18),(1,5,7),(1,5,8),(1,5,9),(1,6,10),(1,6,11),(4,4,9),(4,7,7),(4,7,8),(4,7,9),(4,8,9),(4,8,13),(4,8,14),(4,8,15),(4,9,7),(4,9,8),(4,9,9),(8,8,2),(8,8,3),(8,8,4),(8,8,5),(8,8,6),(8,8,7),(8,8,9),(8,9,4),(8,9,5),(8,9,6),(8,9,7),(8,9,8),(8,9,9),(8,14,14),(8,14,15),(8,14,16),(8,14,17),(8,15,9),(8,15,14),(8,15,15),(8,15,16),(8,15,17),(8,15,18),(8,16,14),(8,16,16),(8,16,17),(8,16,18),(8,17,0),(8,17,1),(8,17,2),(8,17,3),(8,17,4),(8,17,5),(8,17,9),(9,9,4),(9,9,6),(9,9,8),(9,9,9)] :=
  ThirdGrowthNinthSupport.joint_support F J K U i j a b c fa fb fc fd fe ff
    hFseed hJseed hKseed hFbounds hJbounds hKbounds hUbound hJ hK hU
    hprefix hpair hsmall

#print axioms ThirdGrowthNinthSupport.joint_support
