# An absorbing pair that forbids physical completion

Let F be an overflow row with low0, high1, delayed digit0. Let E be its SAME emitted row, with growth0, low1, high1.

For one original coupled step, the emitted E coefficient is y=x mod10<=9. E's original quotient equation is (y+nextHighE)/10=1, with nextHighE<=1. Thus y=9 and nextHighE=1. F's bounded coefficient satisfies x<=18 and x mod10=9, so x=9. Its high1 quotient forces nextHighF=1. The exact successor formulas now give F low0/high1/delay0 and E low1/high1 again. The next emitted D coefficient is0, but no assumption about D was needed.

Induction preserves this pair along an arbitrary finite sequence. If the final low carry of F must meet its initial far high carry, it is both0 and1. This is a sufficient obstruction for every finite physical remaining window, independent of its width.

The generic source has three public endpoints: trapped_step, trapped_path, no_finite_matching_path. All transitions and emissions are the original Agent107 definitions. No finite state table is evaluated. Root owns the separate actual physical row adapter.

Every contributor to the separately preserved nineteen-edge affine-ranking obstruction has this pair. That explains why a centre-aware invariant can discard those contributors even though raw-prefix affine ranking fails.

Native verification is pending. The original outgoing query count remains20000; this proof performs no new query.
