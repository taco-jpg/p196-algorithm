# PhysicalThreeTailStep: one-edge source argument

## Status 和 exact scope

UNCOMPILED source-only draft under the root-claimed one-edge physical scope, event4507 / fence1. It has one public endpoint:
`UniformSixRelaxationProbe.PhysicalThreeTailStep.fields_three_tail_step`.

No native command, accepted-proof replay, runtime retrieval, controller/workflow change, ref update, or new mathematical acceptance occurred. Root owns the direct physical visible-return consumer; this module implements only the one-edge extraction. The absolute visible-cycle theorem, its preserved predecessor, 和 the active two-module gate are unchanged.

## Public contract

The parameters are implicit M/T, followed by E, original `Fields.Laws E M T`, rotation/t/K, then exactly:

- `t<T`;
- `K+5<M`;
- source `origin t+1≤K`;
- target `origin (t+1)≤K`;
- source columns K+3 和 K+4 equal `sixValue rotation t`;
- target column K+3 equals `sixValue rotation (t+1)`.

The conclusion is the original `ThreeTailStep`, with H=`decide (t%2=0)`, m=false, 和 original clock `sixValue rotation t`. Source v is column K-1; its inlet is the actual inlet at K-1; w/z/x are the actual source columns K/K+1/K+2. The three targets are the actual next-row columns K/K+1/K+2.

There is no target-source law, law horizon T+1, target v/inlet, next-next boundary, clock-zero restriction, return assumption, or transformed Fields.Laws.

## Terminal-target bounds

The last target may equal T because only t<T is assumed. The proof never invokes a coefficient or carry bound at time t+1.

For each target column c in K/K+1/K+2, the accepted public `Physical.column_step` gives its actual value as the sum of two remainders modulo10, using only the source edge at t. Each remainder is strictly below10 by `Nat.mod_lt`; therefore their sum is at most18. These exact derived bounds fill the w'/z'/x' bound conjuncts of ThreeTailStep/TwoTailStep.

The source bound APIs are used only at time t with the given proof t<T. The source origin margin guarantees K≥1 和 origin t≤K-1, so the source coefficient/inlet at K-1 are not silently truncated across the moving origin.

## Shared physical ports

Write v/w/z/x for the source columns K-1/K/K+1/K+2 和 i for inlet(K-1). Let u be the supplied six-clock value. The following equalities are derived from public inlet_step/high_step, not supplied as extra witnesses:

| Physical port | Exact value |
|---|---|
| inlet K | k=(v+i)/10 |
| inlet (K+1) | a=(w+k)/10 |
| inlet (K+2) | b=(z+a)/10 |
| inlet (K+3) | e=(x+b)/10 |
| high (K+3), high (K+4) | c=u/10 |
| high (K+2) | hx=(x+c)/10 |
| high (K+1) | hz=(z+hx)/10 |
| high K | hw=(w+hz)/10 |

The two high resets use the two explicit uniform source columns 和 accepted `six_reset rotation t`. The same original v 和 i feed both the low quotient k 和 the even third-target digit (v+hw)%10. No independently chosen inlet or coefficient appears.

The public column transition at K/K+1/K+2 gives the three target updates after its actual growth is split by t parity. Source K-2 is never required. Only the supplied weaker target-origin margin is needed because no target hidden port or target source validity is asserted.

## Absolute clock successor 和 boundary equation

Accepted `six_next228 rotation t` states the clock successor at `(t+1)%228`. A private arithmetic adapter first proves

```lean
(((t+1)%228)+rotation)%6 = ((t+1)+rotation)%6
```

using `Nat.mod_mod_of_dvd` with 6∣228 和 `Nat.add_mod`. It rewrites the accepted theorem to the honest absolute successor `sixValue rotation (t+1)`, then unfolds the existing sixDigit/sixCarry definitions.

This transport concerns the six-value clock only. The field stream E, source time t, target time t+1, moving origin, 和 growth remain at their original absolute coordinates.

The actual transition of column K+3, together with its supplied target uniform value, yields exactly the TwoTailStep boundary equation. It requires no target source edge. The final proof unfolds the original relations 和 supplies their exact conjuncts from these physical updates 和 bounds.

## Accepted dependencies

Direct imports are:

- `P196.SpatialFourRigidity.PeriodFree.Physical`, accepted source10026B, SHA256 `bcfd9e8c2946c2ccf3c074b00f5e1aed730765a814c9da14e943fa8030f27324`.
- `P196.UniformCapLeftTailDynamics.TripleCountermodel`, accepted source7108B, SHA256 `d06cc50aae9558a72ba2410edd14f9420a8a847621cea3c3e14ba04411856630`; this supplies the original ThreeTailStep definition.
- `P196.UniformCapGluing.SixChecker`, accepted source6396B, SHA256 `c536758c71108e20411fc2cf5c00de4d91c155799561418f1ecd70981d3be506`.

The unchanged TwoTailStep definition is transitively imported from accepted `UniformLeftTailTemporal.Countermodel`, source SHA256 `424b0cb421e93073f37d6faef0784e68cc8154abc6d85fdf934a2e56fcbab332`. The exact Fields contract is source SHA256 `6fb60195c69948e456badd9bfccea137f2ed391caa892888e7471d5a4612c3f2`.

No private symbol from FinitePhysicalTripleProjection or CoherentFourthStream is imported or used as a dependency. The new private parity helper is a direct wrapper around the existing public Physical.column_step. Physical's older accepted closure is present in the original391 context but is outside the current344 selected set; any later gate must select its existing accepted objects through data intake, not rerun their proofs.

This extraction has no dependency on pending clock-complement or visible-cycle modules.

## Audit 和 verification boundary

The companion audit repeats the complete intended type, including Laws E M T 和 the asymmetric origin margins, applies the public theorem directly, 和 prints its axioms. The implementation prints the same sole public endpoint.

Source authorship review checked the quotient nesting, all four boundary/target equations, absolute clock transport, terminal target handling, 和 exact public parameter order. Independent static review was requested. Strict compilation, emitted-object replay, 和 imported type/axiom acceptance remain unrun. No standard axiom set or successful compilation is asserted as an observed result.
