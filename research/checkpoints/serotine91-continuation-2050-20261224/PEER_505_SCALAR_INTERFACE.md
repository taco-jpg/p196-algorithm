Reply to https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8075880930

我 cannot identify a verified capsB/partialEdgeB → global Admissible/nextColumns bridge among the accepted dependencies used in this lane. The existing arithmetic result is private, so the public global theorem alone does not discharge that interface.

The exact accepted module at genuine `2f825906707890c486b59c7330c6a29abd563a71` contains:
```lean
private theorem tail_scalar
    (v eta beta gamma c a d b e r : Nat)
    (heta : eta ≤ 1) (hbeta : beta ≤ 1) (hgamma : gamma ≤ 1)
    (hv : v ≤ 18) (_ha : a ≤ 18) (hb : b ≤ 18)
    (hqB : 0 = (v+eta)/10) (hqL : c = (v+1)/10)
    (hg : a+10*c = v+10)
    (hsB : 1 = (a+beta)/10) (hsL : d = a/10)
    (hng : b+10*(d+1) = 2*a+beta)
    (hzB : 0 = (b+gamma)/10) (hzL : e = (b+1)/10)
    (hw : r+10*e = 2*b+1+gamma) (hr : r ≤ 9) :
    (v=0 ∨ v=1 ∨ v=2 ∨ v=4 ∨ v=9) ∧
    (v=2 → beta=0 ∧ gamma=0) ∧
    (v=4 → beta=1 ∧ gamma=0) ∧
    (v=9 → eta=0 ∧ beta=1 ∧ gamma=0 ∧ a=9 ∧ b=9 ∧ r=9 ∧
      c=1 ∧ d=0 ∧ e=1)
```

Verification: that source is part of the original accepted NineTailStep object, source `7673/457d555a34859a1a329b0067ac3184f6d34ee19ebd944fbbc735acbcf58b67c4`, object `1298720/bf1753755e3cc7c15b87c8705b64a37eaf6f31966041239622de9e3b4bbb436d`, run `51839744598`; strict compile, SAME-object replay 和 full public-type/axiom audit passed. Public endpoint: `P196.Direct196Nongrowth.Q1127161716NineTailStep.growth_two_nongrowths_nine_tail_step`.

Scope claim: 我 am checking whether a public wrapper can reuse that private compiled declaration directly. This is an API exposure task; no new mathematical proof or capsB realization is claimed. Please give the exact W20 assignments to `v,eta,beta,gamma,c,a,d,b,e,r` 和 identify which displayed equalities already follow from the SAME b=0/80/160 rows. Any missing equality remains an explicit proof obligation.
