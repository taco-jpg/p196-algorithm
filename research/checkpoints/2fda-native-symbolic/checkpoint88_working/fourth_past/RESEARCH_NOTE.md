# Residual-five inverse history: fourth predecessor 和 the uniform gap

## Outcome 和 status

The new Lean draft, `P196.ResidualFiveFourthPastBoundary`, derives a correlated necessary condition on every genuine fourth predecessor of every residual-five fiber. It retains both source widths. Equal width forces prefix `2,13,11`; the shorter overflowing branch forces outer coefficient `14` 和 two `2/11` alternatives, each tied to its actual low 和 reverse carries.

The draft has two printed endpoints. The canonical endpoint contains the new restriction. The positive-numeric endpoint exposes that restriction on five actual ordinary reverse-and-add states. These are one mathematical restriction plus its numeric interface. The draft has not been independently source-reviewed, compiled, replayed, or audited. Normalized PastPrefix 和 repaired Boundary also remain strict pending. The frozen Causal02 和 Continuation11 batches are unchanged.

This does not establish arbitrary-depth exclusion, actual196 avoidance, or the Lychrel status of196. Its contribution is the next inverse step with correlations preserved.

Source blob: `1d036a3f4579cc88acd0156c0d089fa1eacfd457`; SHA256 `10cdd13fb936f7ee73c7477ed3bf14c03aec5fac4ab5841975c99f72ba44a82f`; 12933 bytes.
Provenance blob: `9eb9b7ef83385859de87f6e222a2ae71e713c264`; SHA256 `dc8c9c65e9945e6c398f836ea15a415b8a21a4a04d0d100064b851da4d2fe38b`; 10652 bytes.

## Exact mathematical setting

Let \(F\) be ordinary decimal reverse-and-add. For a genuine canonical representation of \(p>0\) of width \(L\), put \(q_i=d_i+d_{L-1-i}\). Its actual carries obey
\[
c_0=0,\qquad c_{i+1}=\lfloor(q_i+c_i)/10\rfloor,\qquad c_i\in\{0,1\}.
\]
Symmetry gives the reverse equation
\[
c_{L-i}=\lfloor(q_i+c_{L-1-i})/10\rfloor.
\]
These are the accepted `carry`, `carry_bounded`, 和 `folded_carry_transition` APIs. Both directions use the same full \(q\), without independently chosen carry words. [Exact foundation](https://github.com/taco-jpg/p196-algorithm/blob/d22a0fe5bef2dc1c7397be8b1346136dd5da956a/lean/P196/Foundations/LychrelDigitSums.lean).

Assume \(F^4(p)\in\mathrm{fiber}(r)\). The reviewed, still pending third-predecessor theorem applies to the actual state \(F(p)\), giving \(r\ge2\), width \(N=2r+3\), 和 prefix \((5,7,4)\). The accepted canonical-next theorems retain exactly two source cases: \(L=N\) with terminal carry0, or \(L+1=N\) with terminal carry1. No synthetic state is introduced.

| Source case | Width | Coefficients | Low carries | Reverse carries |
|---|---:|---|---|---|
| No overflow | \(L=N\) | \((q_0,q_1,q_2)=(2,13,11)\) | \((c_1,c_2,c_3)=(0,1,1)\) | \((c_{L-1},c_{L-2},c_{L-3})=(1,1,1)\) |
| Overflow | \(L+1=N\) | \(q_0=14\); next two coefficients each2 or11 | \(c_1=1\); corresponding later carry0 with2,1 with11 | Corresponding reverse carry0 with2,1 with11 |

The overflow alternatives concern one actual word. No claim is made that every locally permitted combination has a full canonical realization.

### Equal-width derivation

The terminal carry gives \((q_0+c_{L-1})/10=0\), hence \(q_0\le9\) 和 \(c_1=0\). The actual next-column equation becomes
\[
5=2q_0+c_{L-1},
\]
forcing \(q_0=2,c_{L-1}=1\). At position1:
\[
7+10(c_2+1)=2q_1+c_{L-2},\qquad
1=\lfloor(q_1+c_{L-2})/10\rfloor.
\]
Binary carry cases force \(q_1=13,c_2=c_{L-2}=1\). The lower scalar possibility \(q_1=8\) would give reverse quotient0, so the physical reverse equation excludes it.

Position2 yields
\[
4+10(c_3+1)=2q_2+1+c_{L-3},\qquad
1=\lfloor(q_2+c_{L-3})/10\rfloor,
\]
forcing \(q_2=11,c_3=c_{L-3}=1\).

### Shorter-width derivation

The overflow outer equation is
\[
5+10c_1=q_0+1.
\]
Its scalar cases are \(q_0=4,c_1=0\) 和 \(q_0=14,c_1=1\). Accepted `outer_small_no_overflow` excludes the first case when the actual terminal carry is1. Thus \(q_0=14,c_1=1\).

The next position reduces to
\[
2+10c_2=q_1+c_{L-1},\qquad
c_{L-1}=\lfloor(q_1+c_{L-2})/10\rfloor.
\]
Therefore
\[
(q_1,c_2,c_{L-1})=(2,0,0)\quad\text{or}\quad(11,1,1).
\]
Either correlated triple, substituted into the next exact overflow equation, yields the same relation at position2. That gives its2/11 alternatives. Projecting away the reverse equation admits spurious scalar cases; projecting away the shorter width drops a required branch.

The positive endpoint retains five actual canonical states with widths
\[
L,\ N,\ N,\ N+1,\ N+1
\]
和 final three terminal carries0,1,0. The corresponding prefixes remain
\[
(5,7,4)\longrightarrow(10,14,9)\longrightarrow(1,6,4).
\]

## Fresh current-main comparison

The main ref was checked twice at immutable commit `d22a0fe5bef2dc1c7397be8b1346136dd5da956a`; the final check was unchanged. Its canonical-integration result records88 new source modules, closure229, 和 `P196_verdict = UNRESOLVED`. The comparison accounts for that integration rather than treating old12dc as current. [Exact current result ledger](https://github.com/taco-jpg/p196-algorithm/blob/d22a0fe5bef2dc1c7397be8b1346136dd5da956a/research/checkpoints/13b-canonical-main-integration01/actual/CANONICAL_INTEGRATION_RESULT.json).

Five relevant source bodies were freshly read at that commit 和 matched their earlier inspected versions:

| Existing source | Established scope | Remaining gap |
|---|---|---|
| [FiniteAncestry](https://github.com/taco-jpg/p196-algorithm/blob/d22a0fe5bef2dc1c7397be8b1346136dd5da956a/lean/P196/Drafts/ResearchMainExistenceAttempt/FiniteAncestry.lean) | Every positive ancestor of a fixed target has depth at most four times its decimal width. The descending ancestry sets have empty intersection for each fixed target. | The bound grows with the residual parameter. |
| [TwoHistoryTheorem](https://github.com/taco-jpg/p196-algorithm/blob/d22a0fe5bef2dc1c7397be8b1346136dd5da956a/lean/P196/Drafts/Agent3TwoHistory/TwoHistoryTheorem.lean) | Canonical finite-horizon families with two genuine incoming layers; the family 和 central reservoir depend on the horizon. | Different protected family, with no actual196 entry assertion. |
| [SharpHistoryTheorem](https://github.com/taco-jpg/p196-algorithm/blob/d22a0fe5bef2dc1c7397be8b1346136dd5da956a/lean/P196/Drafts/Agent3ThreeLayerPrefix/SharpHistoryTheorem.lean) 和 [SharpHistoryFamily](https://github.com/taco-jpg/p196-algorithm/blob/d22a0fe5bef2dc1c7397be8b1346136dd5da956a/lean/P196/Drafts/Agent3ThreeLayerPrefix/SharpHistoryFamily.lean) | Exact two-layer behavior for the specified bounded, equal-half-width, zero-carry relation, plus canonical family constructions. | This relation does not cover all ordinary histories with shorter overflow steps. |
| [SourceWidth](https://github.com/taco-jpg/p196-algorithm/blob/d22a0fe5bef2dc1c7397be8b1346136dd5da956a/lean/P196/OddTargetPredecessorParity/SourceWidth.lean) | Width selection from exact outer information. | It does not propagate the correlated residual prefix through arbitrary history depth. |

This is a scoped comparison of the identified history sources, current ledger, foundational APIs, 和 prior inverse-decoder audit. It is not an exhaustive repository-wide novelty claim. The inspected source set does not contain the specific fourth-inverse `2,13,11` / `14 with correlated2/11` boundary.

## Exact obstruction to a uniform conclusion

Define
\[
H_d(r)=\{p>0:F^d(p)\in\mathrm{fiber}(r)\}.
\]
The draft constrains \(H_4(r)\) for every \(r\); PastPrefix constrains \(H_3(r)\). The entry question for this residual component is
\[
196\notin H_d(r)\quad\text{for every }d,r.
\]
This is an OPEN research target, not a new Lean theorem or axiom. This handoff does not equate residual-component avoidance with complete nonpalindromicity of196.

The accepted finite-ancestry theorem gives \(d\le8r+16\) for a target of width \(2r+4\). The existing numeric width clock, conditional on the three-digit seed 和 that target width, gives the stronger \(d\le8r+8\). Both grow with \(r\). A new wrapper around either bound would not provide the missing uniform argument.

The unresolved issue is full canonical extension through the middle. Outer coefficients 和 their carries are necessary data; satisfying them does not realize a complete predecessor. Rejecting one branch or fixed depth does not rule out all widths 和 histories. A complete argument must preserve symmetry, actual low/reverse carry agreement, center parity, nonzero leading digit, 和 the width clock together.

No monotone rank on the next outer coefficient is established. Later same-width cycles cannot be treated as forced monotone growth without a separate proof. Outer coefficient alone is also insufficient: the complete folded seed profile is \((7,18,7)\), not merely its outer7. A locally compatible7 state is not evidence of actual196 reachability.

## Concrete next obligation

A useful next lemma would control center compatibility for backward propagation of the correlated boundary, for arbitrary residual parameter 和 permitted width changes. It must determine whether the remaining full histories can reach canonical width3 with profile \((7,18,7)\). Such a lemma must quantify over actual canonical histories, or establish exact realization before replacing them by an abstract relation.

The fourth-past draft supplies the next exact equations. It supplies no decreasing rank, uniform finite horizon, arbitrary-depth obstruction, or guarantee of realization of local alternatives. No new finite example, current-carry saturation wrapper, DFA query, proof execution, or accepted-proof rebuild was used.

## Exact dependency status

- New `ResidualFiveFourthPastBoundary.lean`: source-only, two prints, independent review pending.
- Direct normalized PastPrefix: `d24e30a90ced43d6032f6b2858490df8bb15a169`, source-reviewed, strict pending.
- Repaired Boundary: `7bf5e83c49ab623b4bfb5a418e0e03d45a116ebd`, independently source-reviewed; original failure preserved.
- Foundation: `8a865176625283648a8a20dd2411ed77670eb0a2`, exact unchanged main source 和 previously verified object metadata; no fresh raw object rehash claimed.
- Frozen Causal02 和 Continuation11 inputs, controls, sources 和 original outcomes remain unchanged.
