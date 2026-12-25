# Five-row physical geometry

Status: **complete source, native pending**.

Source `b3a40a8355a6515676323e4d33ccb7b5fcb9a2ff` appends physical proofs to contract `8a9ae287c1931688ec5aa5f00d71d181fe1e198c`. Every original definition 和 field is byte-exact. The additional direct import supplies the ordinary public growing_interior_emission theorem from `5eb75bbe2670f295cb76794dee91ab509b3e4e88`. No imported-private resolver or copied private proof is used.

## Scope 和 full API

The SAME r/q/a/b/p rows have widths L/L+1/L+1/L+1/L+2 和 clocks G/NG/NG/G/NG. All five admissibilities, five clocks, 和 four complete finite joins remain explicit in every public theorem.

| Endpoint | Full argument count | Result |
|---|---:|---|
| actual_five_cell_and_next | 23 | Actual ValidFiveCell 和 exact nextFive=actualFive at i+1 |
| actual_five_center_compatible | 22 | Actual CenterCompatible at i=j+6 from L+2=2*j+14 |
| actual_five_initial | 26 | Actual cut1 membership in initialFour |

Literal types: `c7f70d09642a41e9d02613935ccef2229f52fec8`.
Full API: `a92f3ae63ed6cf3e02820b1616dfa658793723c3`.
Three complete imported examples 和 axiom prints: `1e2b4cc3bb44a4cf4611afee33428693490ef44a`.

This component asserts local physical laws, centre geometry, 和 initial membership. It does not assert a finite invariant, whole-tail exclusion, the complementary NG/G clock case, or original196 occurrence.

## Physical transfer

The coefficient-identification lemma uses the ordinary public growing emission twice: r→q 和 b→p. Their delayed high digits are r(i−1)+carry r(L−i) 和 b(i−1)+carry b((L+1)−i). Foundation's nongrowing emission supplies q→a 和 a→b. Thus fiveQ, fiveA, fiveB, 和 fiveP equal the four actual coefficients at indexi.

Each high-carry equation uses folded_carry_transition for the SAME row. Explicit natural-number index identities replace width−1−i by width−(i+1). Every next reflected carry bound comes from carry_bounded. The final emission uses actual nongrowing p output.

The exact successor equality preserves all13 fields: current r coefficient, current r low cut, current b coefficient, five low carry recurrences, 和 five next reflected cuts. The theorem retains exactly1≤i 和 i<L; no additional half-width condition is required.

## Centre compatibility

With i=j+6, the geometric premise yields L=2*j+12=2*i. The following identities hold for every natural j; all relevant subtractions are nonnegative:

- L−1−i=i−1 和 L−i=i.
- L−(i+1)=i−1.
- (L+1)−1−i=i 和 (L+1)−(i+1)=i.
- (L+2)−(i+1)=i+1.

Admissible r symmetry equates r(i) with r(i−1). The r low/high cuts coincide, while its next high cut is its preceding low cut. The q/a/b rows have odd width2*i+1, so their centre coefficients are even by the existing admissibility parity field. Their next high cuts coincide with their current low cuts. The p row has even width2*i+2; the next high cut is the actual forward cut at i+1.

These prove precisely all ten CenterCompatible conjuncts. No centre-meeting premise or separate j lower bound is added. The geometry itself yields i≥6 和 i<L.

## Initial four states

The public list name is initialFour. Its exact13-field rows are:

```text
[12,0,13,1,0,0,0,0,1,1,0,0,1]
[12,0,13,1,0,0,0,0,1,1,1,0,1]
[12,0,13,1,1,0,0,0,1,1,0,0,1]
[12,0,13,1,1,0,0,0,1,1,1,0,1]
```

Explicit heads are r0=12, q0=3, a0=6, b0=13, p0=4, 和 T0=9. The actual low cuts are1/0/0/1/0. Nongrowing q→a forces reflected q carry0; nongrowing a→b forces reflected a carry1; nongrowing p→T forces reflected p carry1. Actual reflected r 和 b carry bits remain free, giving exactly four combinations.

These rows also equal the existing data's four cut1 states after projection[0,3,2,5,6,7,8,9,10,11,12,13,14] from its15-field representation. Data: `a2fece659481030d9e89f69a8aaa090bddcdb649`. Exploration code `bbd5282fca8108ebbaadd2ce6396660944d3aa16` was read only to identify its tuple representation; it was not executed. No new census was run.

The initial theorem retains every full-history premise. Admissibility is its only width premise, so small widths remain in scope. No unsupported earlier-row or actual-orbit hypothesis is introduced.

## Dependencies 和 exact preservation

Accepted Foundation source: `8a865176625283648a8a20dd2411ed77670eb0a2`.
Ordinary growing helper provider: `5eb75bbe2670f295cb76794dee91ab509b3e4e88`, source-reviewed/native pending at handoff.
Two-stage exact full inverse: `81f0b51a30d5621b295965303bc414c55ada2877`.
Partial mathematical checkpoint: `5dd015a2362d75bd89354a482b755e45914e5785`.
Earlier complete source before the requested initialFour name: `6deafe09c74d75d04a4278fb37b0a6ff3492ce87`.

All33 author source/API/inverse checks pass, recorded in `34ddd8d9b68019898c9b818a4c6d81b887afa2bb`. They cover complete source identities, exact contract definitions, all physical premises, full audit argument order, initial data projection, lexical delimiters, 和 absence of forbidden commands. The public helper's seven arguments are checked against its actual source.

No native compilation, Lean execution, kernel replay, accepted proof execution, provider log, runtime artifact payload, workflow activation, or ref operation occurred. Independent source review 和 a controlled first native remain pending.
