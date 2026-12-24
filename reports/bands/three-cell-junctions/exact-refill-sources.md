# Exact refill sources and actual moving-cut compatibility

**Label: LEAN-VERIFIED.** This package resolves specific predecessor obligations for two previously published representatives of the coefficient9 refill target. It does not construct a repeating source, an accepted cycle, or a decimal Lychrel witness.

The existing W20/V3 background, actual carry operators, and complete original `mwNextJ` transport are imported. Coefficients are raw pair coefficients in `0..18`, not decimal digits. Concatenation is `++`; `word A q R = A ++ 9^q ++ R`. Phases below are modulo6 unless an absolute phase is specified.

## The source obligation

The earlier `V3NineRefill` package established a complete phase0 refill splice for

```
E(a) = [a,1,8,3,1,4],       a <= 7,
Eplus(a) = E(a) ++ [10,10,13],
Eplain(a) = E(a) ++ [10,10,4] = E(a) ++ V(0).
```

The terminal4/13 equal-image relation is the already published carry gauge. The source contains an additional three-coefficient block; its production must be established before it can repair an indefinitely repeated tile budget. This package determines the actual phase5 producer for each displayed representative and checks its preceding-phase compatibility. Other internal carry-gauge representatives remain open here.

## Exact terminal13 producer

Define `S(r) = [r,0,14,1,0,12,4,15,6]`. At phase5 and `r <= 3`, its actual high carry is0, its opposed inlet is1, its computed cap successor is `Eplus(2*r+1)`, and its actual RIGHT port is `V(t+1)`.

Conversely, every bounded width9 cap whose actual phase5 cap successor is `Eplus(a)` and whose actual RIGHT port is `V(t+1)` has exactly this form, with `a = 2*r+1` and `r <= 3`. The proof derives coefficients and carries successively from actual normalization equations; it does not enumerate inputs.

`refill_predecessor_complete_splice` gives a positive original splice for this producer. Its hypotheses retain the bounded whole source, actual LEFT low carry1, and actual odd LEFT-port equality. The cap classification does not supply those LEFT premises.

## Preceding even step and original two-splice adapter

An even opposed-cap image of any bounded finite source cannot begin `[r,0,14,1]` when `r <= 3`. Consequently a bounded width9 phase4 source cannot reach `Eplus(a)` through two standard cap maps while retaining the phase5 RIGHT port.

`no_two_original_splices_refill` states this using two complete original `mwNextJ` equations. Both source bounds and both actual opposition conditions remain explicit; the LEFT factors are the actual computed outputs. The proof derives the intermediate width9, both cap equalities, and the phase5 RIGHT-port equality from the complete words. It does not assume arbitrary raw splices preserve a neutral channel.

## Leading neutral emission and arbitrary RIGHT trims

`even_cap_no_zero_fourteen_one` shows that `[0,14,1]` cannot occur anywhere in an even opposed-cap image of a bounded finite source. It retains the actual carry after every earlier coefficient and has no width restriction.

At phase4 every nonempty bounded source has a physical RIGHT port ending in `[5,2]`. Together these facts prove, for all nonnegative `n`, `r`, and `p`,

```
capNext(t,R) ++ capPort(t,R)
  != 9^n ++ S(r) ++ V(t+1)^p.
```

For `p = 0`, the physical final coefficient is2 while `S(r)` ends in6. For `p > 0`, the length equality puts the producer, including `[0,14,1]`, inside `capNext(t,R)`, contradicting the interior-factor theorem.

`no_even_channel_trim_refill_predecessor` is the corresponding original full-word theorem. It retains the actual computed LEFT cap, whole-source bounds, actual opposed inlets, arbitrary additional neutral emission, and every nonnegative RIGHT trim count. Its exclusion concerns this displayed physical factorization. Arbitrary LEFT changes and sectors that cease to be neutral are not excluded.

## Ordinary-tile terminal4 representative

Define `T(r) = [r,10,13,11,0,2,5,5,2]`. At phase5 and `r <= 2`, its actual high carry is0, its opposed inlet is1, its successor is `Eplain(2*r+2)`, and its actual RIGHT port is `V(t+1)`. Every bounded width9 source with this exact target and port has that form. The positive full-splice theorem retains actual LEFT conditions.

`even_cap_no_plain_refill_predecessor` proves that this exact producer has no bounded width9 even opposed-cap predecessor. It uses the actual internal `[13,11,0]` equations and introduces no free inlet. This endpoint retains width9; it is not an arbitrary-trim analogue of the terminal13 theorem.

The `V(0)` block is already present in `Eplain(a)`. This representation does not create a free tile or establish repeated supply. Excluding the two displayed representatives does not exclude other internal carry-gauge representatives.

## Previously selected mirror repair

The published selected mirror7 cap at absolute phase11 is `[1,3,7,11,14,10]`. Its exact zero-inner-cut raw repair is `[3,6,15,3,10,1,11,10,4]`, with actual phase12 high carry0. The raw theorem retains the actual LEFT port; the complete-splice theorem separately assumes it equals `U(12)`. This repair differs from every `Eplus(a)`.

More generally, every bounded phase11 raw output with zero inner trim ends in4, so it cannot directly create an output ending in the terminal13 refill source. This checks a proposed source connection, without extending a trajectory or supplying a finite-survival record.

## Formal organization and provenance

| Module | Endpoints | Role |
|---|---:|---|
|`Terminal13`|3|Exact producer, positive full splice, converse classification|
|`FixedBarrier`|2|Any-width prefix obstruction and two-cap consequence|
|`OriginalSplices`|1|Direct original two-splice interface|
|`Plain`|3|Ordinary-tile producer, full splice, converse classification|
|`PlainBarrier`|1|Exact preceding even compatibility|
|`MirrorRepair`|5|Selected repair, actual port interfaces, nonconnection|
|`Shifted`|2|Interior factor and leading-neutral obstruction|
|`MovingTrim`|2|All RIGHT trims in the stated original channel factorization|

The registry contains19 endpoints in8 modules. Public adaptation changes namespaces/imports and reuses three shared helpers rather than copying their proofs. Private source hashes and successful compile, independent replay, axiom-audit, and semantic-review receipts are retained in the continuation checkpoint. No solver invocation, mask census, parameter scan, or unchanged private kernel rerun was used.

Dependencies include `V3NeutralChannel`, `V3JunctionTail`, and `V3NineRefill`. The original checker and backgrounds are unchanged. The terminal carry gauge is attributed to the earlier W14/N28 mechanism and its published specialization.

## Remaining construction obligation

A sustainable mechanism needs an actually attained source family that returns with all ports and repeat counts accounted for. Open alternatives include other internal carry-gauge representatives, another actual LEFT factorization, or another channel state. These results supply exact source restrictions and positive conditional producer formulas. Ordinary base10 Lychrel existence and the orbit of196 remain unresolved.

## Repository verification

The unchanged `python3 tools/verify.py --changed d8b7b1aaf72b1fb41c55fe9989141e8a61d258d1` gate passed:8 module builds,8 fresh independent `lean4checker` replays, and19 endpoint axiom audits. No changed module reused an earlier official replay. The gate took85.381 seconds with567196KiB peak child RSS, one CPU and an8GiB address-space limit. Only `propext`, `Classical.choice`, and `Quot.sound` were permitted. The public files had already passed separate compile/replay checks before installation.
