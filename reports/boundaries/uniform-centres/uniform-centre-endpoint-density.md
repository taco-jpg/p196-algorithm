# Density restrictions for literal uniform-center endpoint cycles

**LEAN-VERIFIED.** The official changed-files verifier, independent kernel replay, axiom audit, and semantic review passed before publication.

## Exact statement

Let `Cycle K p s` be the unchanged `PaperCentreEndpoints.Cycle` predicate, with `K >= 1`. Its states specify a canonical high block `A`, a central digit `d`, and a zero-padded low block `B`. For a central run length `k`, the represented ordinary integer is

\[
N_K(A,d,B;k)=A10^{K+k}+d\frac{10^k-1}{9}10^K+B.
\]

The graph edges are the existing explicit endpoint arithmetic; they contain no assumed ordinary orbit, chosen overflow clock, or supplied column invariant. Put

\[
G=\operatorname{growth}(K,p,s,p),
\]

the total actual digit growth in a period. For every such cycle, the ordinary width bounds imply

\[
2G\le p\le4G.
\]

If the initial central digit is `3` or `6`, the stronger conclusion is

\[
\boxed{2G<p<4G.}
\]

The central phase period also makes `p` even, yielding the integral version

\[
2(G+1)\le p\le4G-2.
\]

The statements impose no endpoint-width cap, period cap, assumed safety guard, or independently supplied carry schedule. They remain necessary conditions for a cycle. No accepted decimal cycle, positive Lychrel witness, or statement about the full orbit of `196` is supplied.

## Ordinary arithmetic connection

The existing endpoint package supplies canonical ordinary words, exact successor identities, phase orbits, widths, and actual terminal carries. The new `Actual` bridge identifies the complete computed pair-column word with those canonical ordinary states at every time. This includes the reflected high columns and short endpoint widths `K=1,2`.

`Budget` applies the established ordinary width estimates over five full periods. This removes their additive boundary slack and derives the exact period budget. `Phases` proves the rotation identities and the literal `3 <-> 6` phase behavior. The subsequent arguments use the derived actual clocks.

## Excluding half growth

Suppose `2G=p`. The complete finite prefix return forces an alternating actual overflow clock after a temporal rotation. A central run of length three then gives two adjacent fixed physical columns with pair coefficients alternating `6,12`.

Choose the cut `W=K+1`. The endpoint cycle would sustain that actual strip for arbitrarily many pairs of steps. The existing `actual_band_duration_bound` permits at most `2W-1` such alternating pairs. Instantiating the orbit at `2W` pairs contradicts the bound. This connects the established saturation obstruction directly to the literal endpoint cycle predicate.

## Excluding quarter growth

Suppose `p=4G`. An exact potential on the canonical outer coefficient forces, after rotation, the actual clock `(0001)^G`.

The proof uses the four-state predecessor invariant from PRO-R02-d-ce3c for the uniform `6/12` band. Its finite arithmetic check is reduced by the Lean kernel. A rank on the product of an invariant vertex and a boundary coefficient proves predecessor closure for closed temporal words of arbitrary length. The complementary band phase is included. The canonical root is excluded from both invariant languages.

The physical connection uses an actual finite cylinder of the ordinary orbit. Endpoint coefficient closure supplies its temporal seam; uniform center absorption supplies its final cut. Spatial predecessor induction reaches the canonical root and gives the contradiction. Neither periodicity of an unverified carry trace nor a solver verdict is inserted as a hypothesis.

## Prior work and new contribution

The mathematical obstructions are credited to existing work. `PaperSaturated612` formalizes the half-growth obstruction for the original certificate interface. [PRO-R02-d-ce3c](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-6570950342) gives the predecessor invariant and its unbounded paper argument. `PaperCentreEndpoints` supplies the exact ordinary endpoint graph. Existing general decimal width bounds are reused.

The contribution is the checked connection to `PaperCentreEndpoints.Cycle`, together with the previously unformalized quarter-clock inverse-certificate argument used in that connection. Existing results are imported. No finite-horizon replay, repeated census, or new underlying obstruction is claimed.

The strict half-growth conclusion is scoped to central digits `3,6`. It is not extended to the six-phase central-digit cycle `1,2,4,8,7,5`. Candidate searches in that separate phase class retain their original assumptions.

## Verification

Lean 4.19.0, the repository changed-files verifier, independent `lean4checker` replay, endpoint axiom audit, and independent semantic review are the publication gates. The registered reader endpoints are in `lean/registry.d/periodic/centres/centre-endpoint-density/CentreEndpointDensity.json`; source modules are in `lean/P196/Periodic/Centres/CentreEndpointDensity/`.

The complete proof chain compiled with Lean 4.19.0. Independent semantic review passed for the ordinary orbit connection, both band phases, temporal rotation, the final temporal seam, arbitrary widths and repetitions, and the exact numerical scope. The official verifier completed with `ALL CHECKS PASSED` against baseline `b64fe5a7106b63d23cc6a4bf582dd4be30c20635`: all 12 new modules were independently replayed by `lean4checker`, and all 32 registered endpoints passed the axiom audit. Their dependencies use only the permitted `propext`, `Classical.choice`, and `Quot.sound` axioms.
