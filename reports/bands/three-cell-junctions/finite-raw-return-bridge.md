# Exact finite raw return supplies the W20/V3 all-time cycle

Label: LEAN-VERIFIED.

The exact retained T72/J24 finite target is sufficient for an ordinary decimal
all-time certificate. The proof supplies the complete intermediate MovingWall
factorization, all original local junction splices, literal junction closure,
original cycle acceptance, and the positive-seed consequence. No junction
satisfying the finite target is supplied.

## Exact premise and conclusion

All coefficient lists are least-significant first. Let `B0 = P8UniversalPump.cap 0`,
`U0 = P8UniversalPump.tile 0`, `V0 = [10,10,4]`, and `C0 = [10,10]`.
For a finite list `J`, define the complete symmetric coefficient word

```text
F(J,k) = B0 ++ U0^8 ++ J ++ V0^k ++ C0 ++ reverse(V0)^k
         ++ reverse(J) ++ reverse(U0)^8 ++ reverse(B0).
```

Powers here mean the existing list repetition `rp`. The actual raw transition is
the imported definition

```lean
wordStep P = pairs (digits 10 (val 10 P))
```

`wordIter` is its ordinary finite iteration. The main theorem assumes exactly:

1. `J.length = 24`.
2. Every coefficient of `J` is at most18; coefficients are natural numbers.
3. `wordIter 72 (F(J,32)) = F(J,38)` as equality of complete coefficient lists.

`source_exact` and `target_exact` identify the definitions in the proof with these
precise original `MovingWall.mwtm` words. The exterior count stays8; the inner
count changes32→38; the same entire J24 occurs on both sides. No checkpoint at an
intermediate time, periodic narrow-seam ansatz, presumed carry sequence, or
independent length-clock condition is added.

The endpoint `finite_return_lychrel` proves

```lean
0 < val 10 (sourceWord J) ∧ Lychrel 10 (val 10 (sourceWord J))
```

The `Lychrel` predicate is the existing ordinary-base10 all-time predicate.
Every ordinary reverse-and-add step is covered by the original MovingWall
soundness theorem. These original endpoints use the literal-list premise3.
The later [V3NumericalReturn](../../../results/boundaries/moving-wall-regeneration/t72-j24-exact-numerical-endpoint.md) specialization
proves that the exact ordinary numerical endpoint equality implies premise3
for this protected J24 family: it derives equal raw lengths and symmetry before
applying the existing bounded symmetric valuation injectivity theorem.

## Exact central protection

The outer shield is imported from `P8SharpShield`. The new central argument
retains the actual binary carry entering an unknown bounded centre. Suppose a
complete current word is `frame A Q = A ++ Q ++ reverse(A)`, with canonical
digits `X ++ D ++ H` plus the final overflow digit when present. Here `D` is the
normalization of Q at that actual inlet; X and H each have length `A.length`.

Both exterior digit blocks can be enlarged by one position. With overflow1,
the surviving central digit block is `D.tail`; with overflow0, it is
`D.tail.dropLast`. The existing `P8SharpShield.pairs_frame` then gives a complete
raw daughter frame. Equality of the normalized tails at inlets0 and 1 makes the
central daughter independent of the actual binary inlet. This is the theorem
`central_frame_step`; canonical digits are an explicit premise at this layer.

The concrete deterministic trace uses the imported V3 backgrounds. At natural
phase t, write

```text
g(t)          = 1 - t mod 2
k(t)          = 2 + (2 + (t+1)/2)/6
innerCore(t)  = V(t)^k(t) ++ C(t) ++ reverse(V(t))^k(t)
innerBuffer(t)= take(90-t, drop(t mod3, V(t)^31))
Q(t)          = frame(innerBuffer(t), innerCore(t)).
```

Division and subtraction are the natural-number operations used in the Lean
definitions. `FiniteChecks` kernel-checks the following exact facts:

- `Q(0) = V0^32 ++ C0 ++ reverse(V0)^32`.
- For each of the73 rows, the coefficients are bounded, the row has length at
  least2, its head is not9, the two normalized tails agree, its buffer length is
  `90-t`, and its complete length is `194-2*t+(t+1)/2`.
- For each of the72 transitions, `coreStep (g(t)) (Q(t)) = Q(t+1)`.
- At each of the73 phases, `B(t) ++ U(t)^2` is an exact79-coefficient prefix of
  the imported sharp-shield row, whose two possible outward carries give the
  prescribed overflow g(t).

These are complete list checks. The protection claim is not inferred merely
from a count of buffer coefficients or from the absence of9.

`canonical_of_frame` exposes the normalization argument already used internally
by `P8SharpShield.branch_factorization`. The actual high carry is retained.
`core_frames` composes the new central step. For every bounded J24, without any
return hypothesis, the actual row at t≤72 is a frame with exterior length223+t
and centre Q(t). At t72 the protected centre has length86; the desired inner core
has length50, with18 protected coefficients remaining on each side.

## Complete fixed-gauge factorization

The outer shield independently supplies the complete mirrored outer frame. Its
first79 coefficients are `B(t) ++ U(t)^2`. Combining the two proven frames uses
literal list-prefix cancellation. The exterior surrounding `innerCore(t)` has
length `(223+t)+(90-t)=313`, so removing the fixed79-coefficient outer frame leaves
exactly234 junction coefficients.

The extracted junction is defined from the actual full raw orbit:

```lean
junction J t = ((wordIter t (sourceWord J)).drop 79).take 234
```

`orbit_frames` proves, for every t≤72,

```lean
(junction J t).length = 234 ∧
(∀ v ∈ junction J t, v ≤ 18) ∧
wordIter t (sourceWord J) =
  mwtm (B t) (U t) (junction J t) (V t) (C t) 2 (innerCount t)
```

Thus the factorization is of the entire raw word, including both mirrored sides.
The clock `length = 640+(t+1)/2` follows as `orbit_lengths`; it is not assumed.
The intermediate junction can vary freely within this derived234-coefficient
gauge. No length24 intermediate seam or constant narrow shape is asserted.

## From the actual raw step to the original splice

The proof imports `NestedBand.pairs_tm2`, an existing complete raw-list transition.
The finite U/V phase checks supply absorption for both band orientations at both
binary inlets. `nested_hyp` combines these facts with the already-proved original
MovingWall hypotheses.

The `NestedBand.Braw` and `NestedBand.Jraw` aliases are identified with the original
`mwNextB` and `mwNextJ`. The existing reverse-take/drop lemmas handle the rotation
alignment. The published V3 non-junction checks identify the raw cap as
`B_next ++ U_next`, of length59. The raw junction has length257.

Apply `drop 59`, then `take 257`, to the complete raw transition. The source-side
description yields the whole `mwNextJ`. The independently proved successor
factorization yields `U_next ++ J_next ++ V_next`, of lengths20+234+3. This proves
the original splice including both bordering bands:

```lean
mwNextJ 10 (B t) (U t) (junction J t) (V t) (C t) =
  rp (U (t + 1)) 1 ++
    (junction J (t + 1) ++ rp (V (t + 1)) 1)
```

The theorem `orbit_splices` obtains all72 equations before a return is assumed.
No inference from `val` equality, truncated interior-only comparison, or
alternative MovingWall checker is used.

## Literal closure and all-time soundness

The initial extracted junction is exactly

```text
expandedJunction(J) = U0^6 ++ J ++ V0^30.
```

The source equals the original template with this junction at counters(2,2).
The target equals the same template at counters(2,8). Therefore the exact raw
return forces `junction J 72 = junction J 0`; `junction_closes` proves this by
the same literal slice, with no presumed equality of numeric coefficients.

`finite_return_cycle` now applies the existing
`V3JunctionClosure.cycle_checked` to the bounded extracted junctions, the proved
72 splices, and literal closure. Its conclusion is the original `mwcycleOK 10`
predicate. The previously verified ledger has72 edges, sumA144, sumK150, and both
minimum counters2: outer gain0, inner gain6.

`finite_return_all_counters` reuses
`V3JunctionClosure.positive_lychrel_of_junctions`. It proves positivity and ordinary
decimal `Lychrel` for the family with `expandedJunction J`, for every original
counter pair a,k≥2. `finite_return_lychrel` specializes to(2,2), precisely the
integer represented by the frozen source word.

## Attribution and remaining obligation

The mathematical contribution is the concrete finite-return-to-original-cycle
bridge for this T72/J24 predicate. The following established ingredients are
imported:

| Existing result | Reused role |
|---|---|
| `P8UniversalPump` | Exact rec0 phase data; actual raw iteration definitions |
| `P8SharpShield` | Arbitrary-bounded-centre outer protection; canonical carry treatment; mirrored-pairs frame identity |
| `NestedBand` | Complete absorbing two-band raw transition |
| `MovingWall` | Original template, component expressions, checker, counter functions, all-time soundness |
| `V3JunctionClosure` | All non-junction checks;72-edge assembly, counter minima, gains, positivity |

The normalization fact exposed by `canonical_of_frame` is not claimed as new.
The source phase lists, generic raw transition, original checker, and original
Lychrel soundness are unchanged.

This result supplies the finite-return-to-splice implication that
`V3JunctionClosure` explicitly left open. It does not supply any returning J24,
SAT model, solver verdict, formal encoding-equivalence theorem, concrete decimal
witness, or conclusion about196. The remaining constructive obligation is exactly
one bounded J24 satisfying the displayed complete72-step raw return. Existing
unknown solver attempts gain no new coverage merely from this proof.

## Verification

All eight private source modules compiled with pinned Lean4.19.0, then replayed
independently with version-matched `lean4checker`. All32 printed endpoint audits
passed; dependencies lie within `{propext, Classical.choice, Quot.sound}`.
`core_initial`, `core_rows`, and `core_steps` have no axioms.

| Module | Compile seconds | Kernel-replay seconds |
|---|---:|---:|
| `Definitions` | 0.367 | 0.267 |
| `FiniteChecks` | 30.037 | 58.114 |
| `PhaseFacts` | 1.425 | 1.277 |
| `CentralFrame` | 2.031 | 1.124 |
| `CentralIteration` | 2.977 | 1.225 |
| `ProtectedFrames` | 1.931 | 0.569 |
| `Splice` | 1.272 | 0.519 |
| `Bridge` | 3.886 | 0.980 |

Each process used one CPU/thread, an8 GiB address-space cap, and a combined20-minute
compile/replay budget per module. The largest recorded child RSS was2135916 KiB.
No `sorry`, `admit`, custom axiom, `native_decide`, or kernel bypass is introduced.

The publication package adapts only local import paths to
`P196.V3FiniteReturnBridge.*`; namespaces, definitions, statements, proof bodies,
and printed axiom audits are unchanged. The exact import-only correspondence has
been checked. The unmodified official repository gate
`python3 tools/verify.py --changed 405c4e6d3eca580f235841d3b1e8235ac95c09c3`
passed: all eight public modules built and independently replayed, and all32
registered endpoint audits passed. Total gate time was229.480 seconds on one
CPU with an8 GiB address-space cap; peak child RSS was2155292 KiB. Independent
semantic review checked the exact frozen source/target, complete frame and
splice alignment, literal closure, original checker, and all-time conclusion.

No solver, additional query, or replacement checker is introduced by this result.
