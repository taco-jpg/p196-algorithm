# V3ReturnContract

Label: **LEAN-VERIFIED**. Dependency: `V3SourceConnection` at `e596bfc2e1bd3ff1cc5bc3c482ecb669289eee0c`.

This package supplies the exact acceptance predicate for the published four-splice producer/refill block, together with necessary conditions for its continuation and obstructions to two proposed RIGHT-side returns. The missing constructive lemma remains a compatible source domain whose actual carries, complete cap transformations, and neutral/tile stock return together for all time.

## Exact four-splice acceptance

For an arbitrary coefficient list `A` bounded by18, put `P=2::A`. The operations below are the actual transformations from `V3SourceConnection`, with every normalization performed on the complete displayed word:

```text
M = middle 4 P
W = M ++ buffer 5
d = (norm 10 W.tail.reverse 1).2
N = weakMiddle 6 (balancedPrefix 4 P)
f = (norm 10 N.tail.reverse 1).2
```

`OuterPort.block_first_port` proves the first odd LEFT port automatically. `OuterPort.block_second_port_iff` proves that the second odd LEFT port holds exactly when `d+f≤1`. Each of `d,f` is an actual carry in `{0,1}`; neither is a freely selected temporal bit.

`Coupled.four_splices_iff_actual_remainders` states the stronger original-word equivalence, for every neutral parameter `q` and every producer gauge:

```text
fourSplices q m A ↔ d+f≤1.
```

Here `fourSplices` is the conjunction of the four complete `mwNextJ` equations at phases4,5,6,7, with RIGHT trims2,0,2,1. The converse is recovered from the fourth complete word equation: both sides share the same computed suffix, so right cancellation forces the actual LEFT port. The theorem therefore does not assume the port it needs to derive. The accepted finish prefix has first coefficient `16+2*d+f`.

`OuterControl` supplies the exact counterexample `P=[2,7,12]`: its initial head matches the source-band head and its first odd port holds, but its second odd port fails. Thus a matching initial head alone is insufficient. This counterexample does not reject a stronger correlated domain.

## Necessary continuation condition

`PrefixProjection` exposes the existing generic `actual_exit` and `raw_prefix22` proofs from the private prefix analysis. The candidate itinerary from those private files is omitted. This extraction is supporting proof reuse, not a new independent result.

`Continuation.head16_no_four_splices` rules out a junction with first coefficient16 followed by four complete original splices at phases8 through11. Its hypotheses retain bounded source junctions, minimum junction length2 at every displayed state, and arbitrary appended RIGHT suffixes. Each head inlet is computed from the actual full junction remainder. The proof does not assume an independently chosen carry itinerary.

Consequently, `Continuation.continuation_forces_opposition` strengthens the preceding inequality to

```text
d+f=1
```

whenever the accepted block continues through those four further complete splices under the stated bounds. A returning class must therefore preserve the correlated head17/18 alternatives. Preservation of this condition is still open.

## RIGHT-side return obstructions

Write `G5=[10,14,9,2,9,10]`, the actual cap after the published a=5 refill pair. `RightReturn` derives the leading coefficients of its next actual cap transformations. At phase2, a bounded remainder after `[10,14]` produces leading `[0,6]`; the following odd cap/port transformation has first coefficient1. With arbitrary natural neutral-prefix removals and RIGHT tile trims, these facts exclude an immediate two-cut return to the displayed producer, whose first coefficient is12.

`OriginalReturn.no_original_two_splice_return` derives the two required cap cuts from complete original splice equations. It explicitly retains the actual later outside-prefix carry, neutral-count equations, and physical prefix-size ledgers. It does not infer coefficient-word equality from an equality of represented integers.

`FourCuts.no_four_opposed_cuts_to_fibre` strengthens the RIGHT obstruction: from G5 at phase2, four opposed cap/port cuts cannot end in any `gaugeRefillSource a m`, including every valid `a≤7` and all gauges. The actual prefix argument runs through

```text
[10,14,9,2,9,10]
  -> [0,6,4,12] ++ ...
  -> [1,12,9,4+c] ++ ...    (actual c≤1)
  -> [11,4,2] ++ ...
  -> [2,9] ++ ...
```

The proof separately handles a cut that removes the last displayed coefficient in the second line of this argument. Nonnegative neutral removals and RIGHT trims are unrestricted. The final second coefficient9 is incompatible with the refill source's second coefficient `1+9*k1`, which is1 or10.

`OriginalFourCuts.no_original_four_splice_fibre_return` derives all four cap cuts from four complete original `mwNextJ` equations. Its explicit hypotheses are:

- bounded intermediate cap words and outside prefixes, with the stated nonempty even cap;
- actual outside-prefix carry opposition at the later three source states;
- positive neutral reserves at both even source states;
- the four neutral-count equations, charging two copies of each removed neutral prefix;
- the four physical outside-prefix size equations, charging every trimmed three-cell tile.

No cap-image equation or RIGHT-port equation is added as a premise. These conditions describe the precise correlated moving-cut interface; the theorem is not an exclusion of arbitrary integer refactorizations, later returns, other starting caps, or all decimal trajectories.

## Verification and novelty boundary

Nine Lean4.19 modules expose19 audited endpoints. Every module compiled with one CPU under an8GiB address-space limit and passed a fresh replay by official lean4checker4.19. The endpoint dependencies contain only `propext`, `Classical.choice`, and `Quot.sound`. Source hashes, compilation logs, kernel logs, adaptations, and independent semantic reviews are retained in the private continuation archive.

The new work closes the acceptance-predicate gap for one symbolic refill block and removes its two-step displayed-producer return and four-step whole-fibre return under the exact stated interfaces. No longer finite-survival experiment, new solver query, accepted cycle, all-time decimal certificate, or conclusion about seed196 is supplied. The full-source-family producer and compatible return relation remain the active constructive questions.

## Original repository gate

Original changed gate: PASS9builds/9fresh official replays/19audits,65.123727s,526012KiB,oneCPU/8GiB. The repository verifier remained byte-identical at `4f1a3b68fef309d5a0daca574e220f07504031ec091338fb346796c77c5b6a9e`. The command was `python3 tools/verify.py --changed e596bfc2e1bd3ff1cc5bc3c482ecb669289eee0c`; log SHA256 `b1593f765710057592f03e1da5d6b2fa2c4d624e69f25efc297a2b2ca7bd9afb`.
