# Exact local rewrite repair after actual current8 compile failure

The complete source of OneSixFourteenNineReturnFrontier is retained except one28-byte addition inside actual196_one_six_fourteen_nine_incoming. Seven public theorem statements, every explicit imported example/caller, every import 和 all other proof text remain literal.

The actual residual at line680 is [carry q (W-1),0,0,0,t]=[1,0,0,0,t]. The existing hypothesis hg proves carry (columnSum p (W-1)) (W-1)=1; q is the local abbreviation for that same columnSum function. The previous simp list failed to use the unexposed hypothesis head. The replacement is:

```lean
simp only [show carry q (W-1) = 1 from hg,ha0,hb0,hc0]
```

The typed show uses definitional equality to expose exactly the goal's head. It adds no assumption, axiom or theorem statement. This packet is uncompiled; successful Lean verification remains required. The original failure 和 emitted sorryAx diagnostics remain recorded as nonacceptance. The six preceding modules are already accepted 和 must not be rebuilt.
