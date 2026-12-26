# Exact right-boundary dynamics for the decimal W20/V3 junction

Label: LEAN-VERIFIED.

The missing input to `V3JunctionClosure` is a concrete 72-phase returning
junction sequence. This result gives exact local restrictions on that sequence,
using the original `MovingWall.mwNextJ`. It also characterizes the complete
splice at each parity. No returning sequence is supplied.

## Fixed background and source scope

The package imports the existing rec0 cap `B(t)`, W20 outer band `U(t)`, V3 inner
band `V(t)`, centre `C(t)`, and overflow `g(t)=1-t mod 2` from
`V3JunctionClosure.Step`. It does not copy or modify those phase tables.
The general interfaces use natural phases; the imported reduction modulo 24 and explicit
carry-table reduction justify reuse through all three laps of the proposed
72-edge cycle.

Every source junction is a finite list of natural coefficients at most 18.
There is no fixed width assumption. Statements about its terminal coefficient
write it explicitly as `A ++ [x]`; statements about the last two coefficients
write `(A ++ [y]) ++ [x]`. The complete splice premise is always:

```lean
mwNextJ 10 (B t) (U t) J (V t) (C t) =
  U (t + 1) ++ (K ++ V (t + 1))
```

Both bordering bands remain inside this equality. No integer equality is used
as a substitute for list equality, and no target-length or target-bound premise
is silently added. `splice_length` proves `K.length = J.length` from the full
splice.

## Actual carries and the exact terminal projection

The high carry entering the reversed junction is proved, using the actual
outgoing junction carry and the existing centre normalization, to be:

| `t mod 6` | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| `rightCarry t` | 1 | 0 | 1 | 0 | 0 | 0 |

The low carry entering the junction remains the original
`mwcU 10 (B t) (U t)`. For `J=A++[x]`, let `c` be the actual outgoing carry
after normalizing `A` from that inlet. Its bound `c≤1` is proved from the source
coefficient bounds; it is not a free assumed bit.

`raw_reverse` proves the reversed original zipper formula, including the
overflow shift and equal input lengths. `raw_suffix` projects its first three
reversed entries. The full splice therefore implies:

| `t mod 6` | Necessary condition |
|---|---|
| 0 | `x=4` or `x=13` |
| 2 or 4 | `x=1` or `x=10` |
| 1, 3, or 5 | `x+c<10` |

The finite arithmetic equivalence checks every phase modulo 24, every
coefficient `x≤18`, and both carry values. The preceding normalization proof
connects that table to every finite bounded junction, rather than assuming a
boundary stream independently of the junction.

## Exact terminal updates and forced values

If the successor ends in `z`, every splice gives the lower bound
`(x+c) mod 10 ≤ z`. At odd phases it gives the stronger exact formula
`z=2*x+c`, together with `x+c<10`.

At even phases, for `J=(A++[y])++[x]`, let `c` instead denote the actual low
carry after `A`, and let `r=rightCarry t`. The exact update is:

```text
z = (x + floor((y+c)/10)) mod 10
    + (y + floor((x+r)/10)) mod 10.
```

`phase01_forced_tail` uses three consecutive complete splices at phases
`t,t+1,t+2`, with `t mod 6=0`, and bounds on all three sources. It proves that
the terminal coefficients at phases `t+1,t+2` are exactly `5,10`.
The third edge is required to restrict the phase-2 source; it is not omitted.
`phase0_penultimate` proves that a phase-0 source ending in `[y,x]` whose next
terminal is 5 must have `y=1` or `y=10`.

These statements do not force the complete suffix `[10,10,4]`, or any complete
V3 block at later phases. No terminal-block peeling or finite-width exclusion
is asserted.

## Complete odd and even splice characterizations

At every odd phase, `odd_raw` splits the full original junction output into a
length-20 left port, the normalized junction sum, and a length-3 right port.
`odd_splice_iff` proves that the complete splice is equivalent to all three
conditions:

1. The actual high exit `mweJb` equals the existing W20 phase's `highCarry`.
2. The actual low exit `mweJ` is zero.
3. `K` is the coefficientwise sum of the low-normalized junction and the reverse
   of its high-normalized reversed junction.

The high inlet for the last normalization is the proved `rightCarry t`, which
is zero at these phases. The statement holds for arbitrary finite bounded
junctions, including the empty list. It is an equivalence with the original
splice, not a replacement checker or an independently chosen pair of streams.

At every even phase, `even_raw` splits the full output into the same three
regions while retaining the one-position overflow shift. For a nonempty source
`J=A++[x]`, `even_splice_iff` proves that the complete splice is equivalent to:

1. `tailAllowed t x c`, with the actual low carry `c` after `A`.
2. `evenMiddle t A x = K`.

The interior is the low-normalized `A++[x]`, zipped with a high stream consisting
of the actual first normalized digit of `U(t).reverse` followed by the reverse
of `norm 10 A.reverse ((x+rightCarry t)/10)`. The high outer-band normalization
uses the actual high exit from the whole junction. `even_left_port` proves the
complete left boundary for both possible actual exits. The right boundary is
identified with the already-proved reversed terminal projection, so no weaker
interior-only criterion is substituted. This even-phase equivalence requires
a nonempty source; no bound or length assumption is imposed on `K`.

## What the terminal 13 branch means

For `t mod 6=0`, any bounded prefix `A`, and `y=1` or `y=10`,
`phase0_terminal_gauge` proves:

```text
mwNextJ(..., A++[y,4],  ...) = mwNextJ(..., A++[y,13], ...).
```

This is equality of the complete next junction component. The two source lists
are not identified, and the theorem does not preserve the literal return
condition `J72=J0` when a source representative is changed. In particular, a
returning sequence could require terminal 13 even though its successor agrees
with the terminal-4 representative.

The mathematical erasure mechanism is already the PAPER PROOF in
`reports/periodic/packet-erasers/local-carry-gauge20k.md`, with the globally nonneutral version in
`reports/dynamics/collision-fibres/carry-gauge-funnel.md`. No applicable Lean erasure API was found
in the audited public sources. This module supplies only the scoped original
`mwNextJ` formalization needed for these boundary conditions; it does not claim
discovery of the general gauge mechanism.

## Novelty, limits, and verification

The new local obligations are not supplied by `MovingWallLeftPort.Reset`, which
proves a different carry-reset statement, or by `V3JunctionClosure.Step`, which
leaves the complete splice unresolved. The odd decomposition retains both
actual ports, and the even decomposition retains the actual shifted high stream
and the complete right boundary. The old W14/N28 mechanism is explicitly attributed above.

All five modules compile under pinned Lean 4.19.0 and independently replay with
the version-matched `lean4checker`. All 25 registered endpoint axiom audits use
only `propext`, `Classical.choice`, and `Quot.sound`. Private verification uses
one thread and one CPU, an 8 GiB address-space cap, and a combined 20-minute
compile/replay budget per module. The unmodified official repository gate
`python3 tools/verify.py --changed 0f09cf40f99b98f5f275f27eb08a4bd157f322b8`
passed all five builds, all five independent kernel replays, and all25 endpoint
axiom audits. Total gate time was106.581 seconds on one CPU with an8 GiB cap;
peak child RSS was808312 KiB. Independent semantic review checked all five
modules, the original MovingWall definitions, the complete port alignment,
actual carries, exact hypotheses, and W14/N28 attribution.

The exact 72-phase sequence remains missing. The result supplies no accepted
cycle, decimal Lychrel witness, decision about 196, finite-horizon survival
claim, new solver, or computational search coverage.
