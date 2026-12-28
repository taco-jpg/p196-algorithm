# Generic five-older-edge exclusion of every fitted prefix [16,1,X]

## Statement and supplied data

The new public endpoint is
`Direct196Nongrowth.SixteenOneFiveOlderExclusion.physical_five_older_steps_no_sixteen_one`.
Its 24 explicit inputs are six words `c,e,f,g,h,i`, six widths,
an unrestricted natural `X`, five admissibility proofs, five maps, and
`Prefix c LC 16 1 X`. The maps are the supplied physical edges
`i→h→g→f→e→c`; every inference uses those same words and widths.
The conclusion is `False`.

No assumption on the target's third coefficient is added. The theorem does
not choose predecessors or assert actual occurrence. It is a generic
physical necessity under the five supplied edges.

## Target width and the first inversion

The public physical-step admissibility theorem transports `haE` through
`ec` to admissibility of `c`. The prefix already gives `3 ≤ LC`.
If `LC=3`, index 1 is the center, so admissibility makes `c 1` even.
The prefix says `c 1=1`, a contradiction. Thus `LC≥4`.

The exact width definition gives the source fit `LE≥3`. Suppose the
first source grows. Its total carry is 1, and its outer equation is

```
16 + 10 * carry e 1 = e 0 + 1,
carry e 1 = e 0 / 10.
```

This would make the decimal remainder of `e 0` equal to 15, so growth
is impossible. The source is nongrowing and `LC=LE≥4`.
The public even-head inverse at index 0 gives `e 0=8`,
`carry e 1=0`, and `carry e (LE-1)=0`.

At index 1, the exact low and reflected quotients and the emitted second
coefficient 1 give

```
K = (e 1) / 10,
0 = (e 1 + H) / 10,
1 + 10*K = 2*(e 1) + H,
H ≤ 1.
```

The unchanged private `odd_one_scalar` gives `e 1=0`, `K=0`,
and `H=1`. These are the same source's second-column ports.
The argument never solves for `e 2`; admissibility alone gives
`e 2≤18`.

## Three nongrowing zero-second inversions

The literal `physical_small_even_head_zero` helper applies first to
`f→e` with half-head 4, then to `g→f` with half-head 2, and finally
to `h→g` with half-head 1. Its small-even-head growth exclusion and
the public even inverse preserve the common width and give:

| Source | Head | Second | Total carry | carry source 2 | carry source (width−2) |
|---|---:|---:|---:|---:|---:|
| f | 4 | 0 | 0 | 0 | 0 |
| g | 2 | 0 | 0 | 0 | 0 |
| h | 1 | 0 | 0 | 0 | 0 |

All three source widths remain at least 4. No new fit assumption appears
in the public interface.

## Third-column contraction

For any of those three sources `p` and its supplied target, write
`x=p 2`, `H=carry p (L-3)`, and `K=carry p 3`.
The exact transition at index 2 gives

```
K = x / 10,
0 = (x + H) / 10.
```

The second equality implies `x+H<10`; in particular `x≤9` and
`K=0`. The nongrowing output equation therefore simplifies exactly to

```
target 2 = 2*x + H.
```

Since `H` is natural, `2*x≤target 2`. Applying this to the three
supplied edges gives the complete chain

```
e 2≤18,
2*(f 2)≤e 2,  hence f 2≤9,
2*(g 2)≤f 2,  hence g 2≤4,
2*(h 2)≤g 2,  hence h 2≤2.
```

The new private helper proves this general contraction directly from
the same word's low and reflected ports. It needs no separate bit
bound on `H`.

## Final edge and contradiction

The supplied edge `i→h` has target width at least 4, so `LI≥3`.
The same word `h` has prefix `[1,0,h 2]`. The copied transport helper
turns this into the emitted prefix of `i`. The public, separately
source-reviewed theorem
`Direct196Nongrowth.OneZeroThirdLower.one_zero_third_lower` then gives
`9≤h 2`. This contradicts `h 2≤2`.

## Exact reuse and scope

Six whole private declarations are copied literally from
`SixteenOneZeroFiveOlderSteps` source
`e9cc4f061e0b3dfccd75973d02743a2a12123484`:

- `small_head_zero_scalar`
- `odd_one_scalar`
- `emitted_prefix`
- `source_fit_three`
- `small_head_zero_nongrowing`
- `physical_small_even_head_zero`

The conservation packet records their exact original byte ranges, complete
bodies, and identities. They are source-only private reuse, with their
existing PI56 review attributed separately. The new module does not import
the old third-zero-only module and does not claim an accepted private API.
The old complete source, audit, and public result are preserved.

The minimal project import graph has five nodes and five edges: the
existing Foundation, PrefixObstruction, and PhysicalTransport originals,
the source-only OneZeroThirdLower supplier, and the new module. The donor
source is additionally retained as construction provenance, giving a
six-record preservation corpus with seven project edges.

All three original dependency descriptors and their restoration contexts
are retained literally from the existing preparation. No acceptance,
descriptor promotion, controller selection, reference update, or native
execution is performed here.

## Evidence status

This packet contains author source construction, exact text/API checks,
and the full imported audit. It has not been elaborated, compiled,
replayed, or audited by Lean. Independent whole-source review is pending.
BP separately corroborated only the scalar contraction and the caps
18→9→4→2; that message is not a source or native review.
