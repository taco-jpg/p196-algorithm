# Exact junction obligations for the rec0/W20/V3 background

Label: LEAN-VERIFIED.

This result isolates the unknown part of a specific ordinary-decimal all-time
construction. For the fixed rec0/W20 exterior and V3 inner band, bounded junctions
automatically satisfy every original MovingWall edge check except the complete
junction splice. A sequence satisfying exactly 72 such splices and literal closure
passes the original cycle checker and therefore gives positive Lychrel seeds.
No junction sequence satisfying those premises is supplied.

## Fixed background and natural phases

`Phases.lean` imports the existing `P8UniversalPump.Data` and `MovingWall.Cert`.
It uses the already-published root heads and outer bands through
`P8UniversalPump.cap` / `tile`, and the six inner-band phases from
`N76AssemblyMod11.innerBands`. In least-significant-coefficient-first order:

```text
V0 = [10,10,4]   V1 = [5,2,5]   V2 = [10,4,10]
V3 = [2,5,5]     V4 = [4,10,10] V5 = [5,5,2]
```

The exact definitions at any natural phase `t` are:

```text
B(t) = rec0 cap at t mod 8
U(t) = W20 tile at t mod 8
V(t) = inner band at t mod 6
g(t) = 1 - t mod 2
C(t) = prefix of periodic V(t), of length (2 + (t+1)/2) mod 6
pC(t) = 1 + (length(C(t)) + g(t))/6
```

All divisions are natural-number division. `background_reduce` proves that every
component, growth value and trim count at `t+d` equals its value at
`(t mod 24)+d`, for arbitrary natural `t,d`. `background_periodic` states the
resulting period-24 identity. Thus the later proof reuses all three 24-phase laps
through an explicit Lean theorem; a finite table alone is not extrapolated.

## Complete original edge reduction

The source is the original template
`MovingWall.mwtm B U J V C a k`. Each prospective edge uses trims
`pB = pJL = pJR = 1` and the displayed `pC(t)`.

For any finite `J` with all coefficients at most 18, the existing `MWHyp` carry
lemmas bound its actual low and high outgoing carries by one. The proof retains
these two actual junction-dependent values. A kernel check covers all 24 fixed
background phases and both independent binary values of each exit carry.
`actual_checks_iff_static` is definitional equality with the original
normalization formulas.

`nonjunction_checks` then proves, for every natural phase and every bounded
finite source junction:

- The actual overflow is `g(t)`.
- The original normalized-digit nonpalindrome guard holds.
- `mwNextU` and `mwNextV` are the prescribed next bands.
- `mwNextB` is the prescribed next cap followed by one next outer tile.
- `mwNextC` is the prescribed next centre with the exact `pC(t)` inner tiles.

The background coefficient bounds, nonempty required blocks and nonzero root
coefficient are also proved. No junction length is assumed. In particular, the
proof does not replace the original digit guard by an unsupported inference from
pairword symmetry.

The main one-step endpoint `edge_iff_junction` is an equivalence with the original
`MovingWall.mwedgeOK 10`, leaving exactly this raw-list equation:

```lean
mwNextJ 10 (B t) (U t) J (V t) (C t) =
  rp (U (t + 1)) 1 ++ (Jnext ++ rp (V (t + 1)) 1)
```

Both bordering blocks remain part of the equality. Dropping those blocks and
checking only the proposed interior successor would be a different condition.
Integer equality is never substituted for coefficient-list equality.

## Exact 72-edge closure and all-time consequence

Let `J : Nat → List Nat`. The theorem `cycle_checked` assumes only:

1. For each `t < 72`, every coefficient of `J t` is at most 18.
2. For each `t < 72`, the displayed splice equation holds with successor `J (t+1)`.
3. `J 72 = J 0` as literal lists.

The background is fixed by the definitions above. `edges` merely assembles the
72 original `MWEdge` structures; it is not a new checker. `chain_checked` uses the
original chain predicate, while `end_components` verifies every final component.
The natural-phase theorem closes B/U/V/C at phase 72. The supplied junction
identity closes the remaining component.

`cycle_ledger` proves the exact original-checker values:

| Quantity | Value |
|---|---:|
| Number of edges | 72 |
| `sumA` | 144 |
| `sumK` | 150 |
| `minA` | 2 |
| `minK` | 2 |

`cycle_counters` additionally proves that the original counter functions map
`(a,k)` to `(a,k+6)` whenever `a,k ≥ 2`. The outer gain is zero and the inner gain
is six, with every intermediate reserve requirement covered by the exact
minimum-counter functions.

`positive_lychrel_of_junctions` applies the existing
`MovingWall.lychrel_of_mwcycle`. Under precisely the three junction premises above,
it proves positivity and ordinary base-10 `Lychrel` for
`val 10 (mwtm (B 0) (U 0) (J 0) (V 0) (C 0) a k)` for every `a,k ≥ 2`.
`positive_seed_at_two` supplies the explicit permitted starting pair `(2,2)`.
The original all-time theorem covers every ordinary reverse-and-add step.

## Scope and prior work

The new obligation supplied is the exact arbitrary-bounded-junction reduction
for these fixed backgrounds, together with verified natural-phase reuse and the
72-edge all-time application. General MovingWall soundness already existed and
is imported. The phase data and exterior normalization facts already existed and
are imported. `MovingWallLeftPort` proves a distinct carry-reset/index statement;
`N76AssemblyMod11` proves distinct necessary modular filters for its moving
length-18-seam assembly. Neither supplies the equivalence proved here.

This result assumes no accepted edge or cycle as a replacement for the unknown
junction equations. It also supplies no actual returning sequence, SAT model,
formal encoder equivalence, global N76 exclusion, or decimal Lychrel witness.
A finite 72-step raw return alone is not asserted to imply the local splice
premises. The retained construction must still produce literal junction states
that satisfy them. The private mass-based hand-construction diagnostics are not
part of this publication.

## Verification

All three modules compiled under pinned Lean 4.19.0 and replayed independently
through version-matched `lean4checker`. All 18 public endpoint axiom audits passed,
with dependencies contained in `{propext, Classical.choice, Quot.sound}`.

| Module | Compile seconds | Kernel-replay seconds |
|---|---:|---:|
| `Phases` | 1.374 | 0.722 |
| `Step` | 5.898 | 4.432 |
| `Cycle` | 3.384 | 1.325 |

The largest recorded child RSS was 1008184 KiB. Every process used one thread and
one CPU, an 8 GiB address-space cap, and a combined 20-minute compilation/replay
budget per file. Counter minima are proved structurally; the cycle application
uses the original counter specifications with explicit additive cancellation.
The unchanged official gate on the installed public package also completed
successfully, building all three new modules, independently replaying all three,
and auditing all 18 registered endpoints:

```sh
python3 tools/verify.py --changed dbd43b96fafdd16937d973c3d5f2e7f496a43373
```

It returned `ALL CHECKS PASSED` in 274.963 seconds with one CPU, an 8 GiB
address-space cap, and 1225284 KiB peak child RSS. The Lean sources, registry and
result note match the privately verified package byte for byte. Independent
semantic review checked all six files, including the exact source bounds,
all five endpoint closures, counter minima, gains, positivity and all-time scope.

No solver, additional query, or replacement checker is introduced by this package.
