# V3 protected-front / W20 complete-return interface audit

## Status 和 ownership

This is a source-interface audit, not a new proof, cap construction, projection, or state census. The W20 snapshot is [main becb5246df580cdf1a108cacb4d5fcd212b1276e](https://github.com/taco-jpg/p196-algorithm/tree/becb5246df580cdf1a108cacb4d5fcd212b1276e). The accepted V3 timing source is [180769d9d2749fa77b8ae7711dadb7da11f83234](https://github.com/taco-jpg/p196-algorithm/tree/180769d9d2749fa77b8ae7711dadb7da11f83234), verified by run51534837092/job159269536807.

After the reuse request [481/8024901715](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8024901715), owner494839 explicitly confirmed in [8024998089](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8024998089) that the actual-prefix binder does not supply a forall-capsB-to-complete-return theorem. The later [assembly claim8025112903](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8025112903) owns the missing W20 assembly. Its proposed geometry is unverified. Complete cap construction remains4363-owned; the shared four/five-cell extension remains494839-owned.

## Accepted interfaces 和 exact pins

All paths below are relative to `lean/P196/`.

| Source | Git blob | Relevant interface |
| --- | --- | --- |
| W20ScalarT240/Spec.lean | de7351243e4138128234e625253cd72c0a45e6e8 | capsB checks240 complete local edgeB predicates, including239→0 |
| W20ScalarT240/GaugeLists.lean | 50e57a8dc9a80b9eec7d0e7a0cb0b5e033561c20 | norm_eq_repository; edge_raw_eq |
| W20ScalarT240/GaugeDraft.lean | a9bfccebe35dcfae3b0c88b6d108a534a3c7f880 | rawR_zero; edgeR_zero; capsR_zero |
| W20ScalarT240/GaugeCycle.lean | d523b17e8f6c89a6c20743b90649df06c2535dd4 | cycle_transport_of_edge transports cap predicates |
| P8UniversalPump/Iteration.lean | e71a9250008d4d0e4b9ee363dbf43e509d129f2e | core_return_all_widths; orbit_wordIter |
| P8ReturnReachability/Trace.lean | c3e09b525584e8367198452680192b11b24e1f1b | trace_return_all_widths requires TraceShield 和 a complete return |
| P8ReturnReachability/Check.lean | a4abe1cbf3510fcc24b9d861da3a94b0cc708e42 | checked_certificate requires an accepted actual full-word run |

The local window equation is precisely:
```lean
theorem edge_raw_eq (r width t : Nat) (src dst : List Nat)
    (he : edgeR r width t src dst=true) :
    rawR r width t src=
      if advance t=1 then (leftRow ((t+1)%240)).getD (cut t%20) 0::dst
      else dst++[scalarR r ((t+1)%240)]
```

The same module proves `norm P c = Agent120.Neutral.norm 10 P c`. Specializing rotation0 uses the existing `edgeR_zero` 和 `rawR_zero`. These facts retain the actual local exits; they do not assemble the surrounding lattice, scalar stock, mirrored half, or complete returned word.

The accepted global consumer has the following explicit premise:
```lean
theorem core_return_all_widths (t : Fin 8) (T e : Nat) (C : List Nat)
    (hC : ∀ v ∈ C, v ≤ 18) (hphase : phaseIter t T = t)
    (hcore : coreIter t C T =
      rp (tile t) (T + e) ++ C ++ rp (tile t).reverse (T + e))
    (q : Nat) (hq : T ≤ q) :
    wordIter T (template t q C) = template t (q + e) C
```

Neither this theorem nor the finite TraceCheck framework derives `hcore`, an actual full traversal, or a complete return from `W20ScalarT240.capsB`.

## Owner-proposed assembly: unverified

The proposal in8025112903 puts a periodic lattice segment of length `20*t+cut(t)` before the actual cap row inside the evolving core, with scalar-stock lengths `[2,1,1,2]` across `t%4`. The proposed stock law is

```text
L(t+1) = L(t) + clock(t) - 2*advance(t).
```

At240 the proposed lattice length is `20*240+cut(240)=4860=20*243`. For the proposed initial core `C0 = row0 ++ [8,8] ++ row0.reverse`, this targets the missing identity

```text
coreIter 0 C0 240 =
  rp (tile 0) 243 ++ C0 ++ rp (tile 0).reverse 243.
```

This is the intended T240/e3 input to `core_return_all_widths`, not an established consequence of local acceptance. The `20*t` term records growth inside the core while the template theorem consumes exterior tiles; it is not240 additional physical exterior tiles. The owner must prove the normalization, crop, stock, 和 closing-row joins.

## Separate obligation before V3 ReturnTiming can apply

Even an accepted generic W20 complete return would still need an original-source embedding. A sufficient interface is:
```lean
hraw : wordIter T W0 = W1
hstart :
  val 10 W0 = SourceCapture.originalValue neutral (a+1) inner c
hfinish :
  val 10 W1 = SourceCapture.originalValue neutral' (b+1) inner' d
ht : T < 88*(a+1)+79
-- c d : Fin 2
```

The existing `P8UniversalPump.orbit_wordIter` then supplies the actual ordinary equality required by the accepted `V3ProtectedFront.ReturnTiming.original_return_time_before_contact`, whose conclusion is `T+88*b=88*a`. Here the actual exterior counts are `a+1` 和 `b+1`; neutral parameters designate blocks of length `neutral+3`. At T240, an initial actual exterior count at least2 supplies the protected interval.

This is a complete-integer source identification. A cap projection, matching head, local inward carry, or cap-row closure does not provide it. No inspected accepted interface identifies arbitrary scalar-centre W20 sources with either original V3 suffix choice.

The phase alignment is also explicit: `SourceCapture.originalValue` evaluates the raw phase4 word, while its actual pairword at ordinary time0 has phase5 和 potential23. A generic phase0 core return cannot be substituted without a proved phase-specific source identification. The raw phase4 word must not be treated as its own actual pairword.

Consequently this audit supplies no exclusion of arbitrary capsB, W23, an exceptional head mask, or a different source class. Assembly remains with its owner; the additional original-source embedding remains a distinct proof obligation.
