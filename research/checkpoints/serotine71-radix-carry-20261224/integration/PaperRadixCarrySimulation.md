# Exact local carry simulations force equal radices

**Status: standalone Lean verification passed; canonical repository gate pending.**
Exact source `07c7232b...` passed strict Lean4.19.0 compilation, official kernel
replay of the identical object, 和 an imported explicit-type/axiom audit in
[run51659401171](https://github.com/taco-jpg/p196-algorithm/actions/runs/51659401171),
job159684646247. Canonical repository verification remains a separate receipt.

## Original research 和 exact statement

Original mathematical author: **Agent219**. Original source:
`reports/REPORT_219.md`, section6A, equation(15). Lean formalization:
**Serotine formalizer71**. This contribution formalizes that existing local
algebraic classification.

For \(b,B\ge2\), let
\(\phi:\{0,\ldots,b-1\}\to\{0,\ldots,B-1\}\) be injective, with
\(\sigma:\{0,1\}\to\{0,1\}\). Assume **every** valid source column
\(x,y<b\), \(c\le1\) satisfies

\[
\phi(x)+\phi(y)+\sigma(c)
=\phi((x+y+c)\bmod b)+B\,\sigma(\lfloor(x+y+c)/b\rfloor).
\]

Then \(B=b\). On the original finite domains, the permitted map pairs are

\[
\phi(d)=d,\quad\sigma(c)=c,
\qquad\text{or}\qquad
\phi(d)=b-1-d,\quad\sigma(c)=1-c.
\]

Both pairs have complete `Simulation b b` constructors. A simulation therefore
exists precisely when the radices agree. For every positive block width \(k\),
exact injective simulation of all binary addition columns into radix \(10^k\)
is impossible.

## Specification 和 scope

`Simulation.column` retains every source digit pair 和 both incoming carries.
The carry map is not assumed injective. The maps remain unconstrained outside
`d < b` 和 `c <= 1`. The complement constructor verifies both possible
outgoing carries. No original hypothesis or valid column is removed.

This result covers **REPORT219 section6A only**. The section6B literal-template
congruences, section6C specified small-code counterexamples, 和 broader
REPORT209 source mapping retain separate obligations. Contextual encodings,
several-step simulations, restricted orbit languages, canonical leading digits,
physical return cycles, 和 the decimal196 conjecture remain outside this theorem.

The single module `P196.PaperRadixCarrySimulation.Basic` imports only `Std`.
There are no project-module dependencies, `sorry`, `admit`, custom axioms, or
`native_decide`. The source keeps `autoImplicit false` 和 `Elab.async false`.

## Registered endpoints 和 observed axioms

| Endpoint | Exact role | Observed axioms |
|---|---|---|
| `PaperRadixCarrySimulation.classification` | Complete finite-domain classification | `propext`, `Quot.sound` |
| `PaperRadixCarrySimulation.target_radix_eq` | Equal-radix necessity | `propext`, `Quot.sound` |
| `PaperRadixCarrySimulation.column_law_classification` | Direct equation(15) statement | `propext`, `Quot.sound` |
| `PaperRadixCarrySimulation.identitySimulation` | Complete identity constructor | `propext` |
| `PaperRadixCarrySimulation.complementSimulation` | Complete complemented constructor | `propext`, `Quot.sound` |
| `PaperRadixCarrySimulation.both_map_pairs_exist` | Both exact pairs realized | `propext`, `Quot.sound` |
| `PaperRadixCarrySimulation.simulation_exists_iff` | Existence iff equal radices | `propext`, `Quot.sound` |
| `PaperRadixCarrySimulation.no_binary_decimal_block_simulation` | Every positive decimal block width excluded | `propext`, `Quot.sound` |

The separate imported audit checks all eight explicit endpoint types, four
definitional constructor-map projections, 和 all eight axiom lists.
Each actual stage returned0. Strict compilation used `warningAsError=true`.

## Exact acceptance evidence

| Evidence | Value |
|---|---|
| Source commit | `4be12b82249e5f5b759795838be917f3fc4e091d` |
| Source SHA256 | `07c7232bf736f112bcc1dbced11457faa68c0c0e5a716920b4b0890b6c25436d` |
| Same replayed object SHA256 | `014dde63ff1f325fcf2e3a19893cd8a7707334aa7796e117819dca052e6d08d9` |
| Imported audit SHA256 | `1642d6db45bee1e0c5fb73bbdcaaafa246475066ca718de91d8a7a10f31cba14` |
| Original evidence ZIP SHA256 | `309408c2ecadb80651fe8f7a65a1b7700d0f5548080dc8d35dc389217ef13861` |
| Original evidence ZIP Git blob | `c8bc81f3a8b82af5b4f52ea77a8e31f26bf6cada` |
| Raw run.json SHA256 | `f8921bfb3b1674e77325394b76f048d2c9f92ae46645ec1db0c7172ad94eefc5` |
| Lean compiler | `4.19.0`, compiler commit `6caaee842e94` |
| Official checker source commit | `e11f65c651edd58d68ba260015d2bfde5102cd7f` |
| Compile / replay / imported audit | `1.569983864s` / `0.817307058s` / `0.315844079s` |

Original REPORT219 SHA256:
`8d384636c815b2a7dc574c2d4517e07d7481df180cffd00f484159acb46caebb`;
original Git blob `3f59834f8d48046e685a3dd77b218a81d5a3bd0f`.
The original research file remains byte-identical.

## Source history 和 integration record

Independent source review began with
`2408af9be59d900223335bc7d5ebe62bccb6ba5758c9bf0c54f3fc1c277ff2bf`.
Adding only `set_option Elab.async false` produced
`85b4795e5ffb3db2f2c5f49613409a65be58be8d63aa087ab43a6695b8c8eea8`.
The first actual Lean diagnostic concerned a quotient-dichotomy tactic.
An exact Core-lemma repair using `Nat.lt_or_eq_of_le`,
`Nat.le_of_lt_succ`, 和 `Nat.lt_one_iff` produced accepted source
`07c7232b...`. All original statements 和 assumptions are unchanged.
The earlier runtime thread-creation failure 和 failed tactic attempt remain
preserved separately; neither counts as acceptance.

Canonical integration uses this report, one source module, one registry
fragment, the narrow section6A coverage annotation, 和 the legacy-audit row.
The protected legacy-audit edit requires its exact preservation receipt.
The canonical gate must record its actual base, tree, build, replay, 和 endpoint
audit. The standalone receipt supplies no invented canonical acceptance.
