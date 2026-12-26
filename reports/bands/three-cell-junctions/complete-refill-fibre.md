# Complete refill source fibre and complementary-buffer replenishment

**Label: LEAN-VERIFIED.** This package classifies every bounded width9 source of the published refund cap, derives that family directly from an original full-word refill equation, and couples the entire family to the exact complementary-buffer pair. It does not construct a repeating source or a decimal Lychrel witness.

All coefficients are raw pair coefficients in `0..18`. The original W20/V3 normalizer, background, actual carries, and `MovingWall.mwNextJ` are unchanged. `word A q R` means `A ++ 9^q ++ R`.

## 1. The complete source family

For `a <= 7` and eight independently quantified `Fin 2` entries `k1,...,k8`, define

```
G(a,k) = [a,
  1+9*k1, 8+9*k2, 3+9*k3, 1+9*k4,
  4+9*k5, 1+9*k6, 1+9*k7, 4+9*k8].
F(a) = [a+10,a+1,9,11,4,5].
```

At every phase `t % 6 = 0`, the actual high carry of `G(a,k)` is0, its opposed inlet is1, its computed cap image is `F(a) ++ V(t+1)`, and its physical RIGHT port is another `V(t+1)`.

`gauge_refill_fibre_iff` proves the converse: for a bounded cap R of length9,

```
capNext t R = F(a) ++ V(t+1)
    iff there exists k with R = G(a,k).
```

No RIGHT-port hypothesis is needed for this converse. The actual port follows for every classified source. The proof extracts the bits from the actual reverse normalization carries, forces the source head and actual inlet from the first output coefficient, and solves the successive coefficient equations. This is symbolic normalization algebra, without enumerating masks or calling a solver.

The internal `+9` carry-gauge mechanism is prior W14/N28 work. The new result is the exact fibre over this specified physical refund target, including the converse. The terminal13 and ordinary-tile representatives in `V3RefillSources` are two members of this family; their separate predecessor obstructions did not exclude the full fibre.

`gauge_refill_complete_splice` supplies the positive original even splice for each source. It retains source bounds and the actual LEFT low-carry-one condition. The output contains `F(a)` followed by two V tiles. The source already has nine coefficients; this is not a free tile or a reachability claim.

## 2. Direct original full-splice equivalence

`Original.original_refill_iff` strengthens the interface. Assume phase0, `a <= 7`, a nonempty R, whole-source bounds, and actual opposition

```
lowCarry t A + highCarry t R = 1.
```

Then the original full equation

```
mwNextJ ... (word A (q+1) R) ...
  = U(t+1) ++ word (leftEven t A 1 0) q F(a) ++ V(t+1)^2
```

holds exactly when `R = G(a,k)` for some k. Source width9, the cap image, and the RIGHT-port equality are not assumptions of this endpoint.

The proof aligns complete words using the true even LEFT length, cancels the identical neutral run, derives R.length=9 from the physical RIGHT-port length, and then obtains the exact cap image before invoking the fibre theorem. In the reverse direction, the classified actual high carry and the opposition premise give the required actual LEFT inlet. This equivalence concerns the stated opposed-channel factorization, not arbitrary resegmentations or nonneutral sources.

## 3. Actual outside-prefix boundary map

The imported complementary buffer is `Q_t = dual(V_t)`, where `dual` reverses a word and complements each coefficient against18. The earlier `V3ComplementBuffer` package isolated the intermediate actual carry needed for whole-buffer preservation.

`Suffix` factors the entire intermediate prefix for an outside source `P ++ [z]` as `stem ++ [r]`, with

```
r = (head(Q_t) + lowCarry t (P ++ [z])) % 10
      + (z + head(Q_t)/10) % 10.
```

Here `stem` is the explicitly computed full remaining finite prefix, not an arbitrary carry input. The required intermediate exit equals1 exactly when

```
10 <= r + lowCarry (t+1) stem.
```

The complete following odd prefix is also factored, with final coefficient

```
(r + lowCarry (t+1) stem) % 10 + (r+1) % 10.
```

These formulas retain the actual incoming carry at the cut. They do not replace it with a freely chosen bit and do not prove a preserved prefix class.

## 4. A literal refill supplies the extra buffer

Suppose an actual even RIGHT cap satisfies

```
capNext t R0 = R1 ++ V(t+1),
capPort t R0 = V(t+1).
```

The complementary LEFT image then contains two complete copies of `Q_(t+1)`. One comes from the existing buffer, and the other from the literal trailing V tile in the computed RIGHT cap. `BufferedPair.even_refill_buffers` proves this exact word regrouping.

At the next odd step, the outer one of these two buffers forces the required actual intermediate carry. Consequently `odd_refill_buffer` preserves a full inner buffer for every bounded earlier prefix, without an extra carry-one hypothesis on that prefix.

The complete original raw equations are registered separately: even RIGHT trim2, then odd RIGHT trim1. They retain both actual RIGHT conditions, source bounds, and the actual odd LEFT-port equation. The odd LEFT port is not supplied by a complementary carry identity.

This replenishment statement does not apply unchanged to an odd trim0 repair. Absorbing the RIGHT V tile into the cap also changes the complementary LEFT factorization and can consume the displayed buffer. Such a step needs its own exact word and counter accounting.

## 5. Coupling every source in the fibre

`Coupled.buffered_gauge_pair` instantiates the preceding mechanism for `G(a,k)`, with arbitrary bounded earlier prefix P and every neutral length q. The initial LEFT cap is

```
(P ++ Q_t) ++ dual(G(a,k)).
```

The proof derives all source coefficient bounds and both actual RIGHT-port equations from `gauge_refill_cap` and the published coefficient9 entry identities. No independent prefix low-carry premise or RIGHT-port premise remains.

The first original splice has RIGHT trim2 and the second trim1. The returned RIGHT cap is `[2*a,2*a+4,9,2,9,10]`; the returned LEFT expression contains a whole `Q_(t+2)` before its complementary cap. The actual odd LEFT-port equality is still an explicit hypothesis. The neutral source count is q+1 and the returned count is q.

This is a local replenishment theorem for the whole symbolic source family. It does not say that the returned cap is another `G(a,k)`, that the outside prefix repeats, or that the neutral and V stocks remain nondepleting.

## Verification and remaining obligation

| Module | Endpoints | Role |
|---|---:|---|
|`Gauge`|3|Symbolic family, converse classification, positive original splice|
|`Original`|1|Full original-splice iff with width and cap equations derived|
|`Suffix`|4|Actual complete boundary factorization and carry threshold|
|`BufferedPair`|4|Exact two-buffer replenishment and original raw equations|
|`Coupled`|1|Whole gauge family joined to the complementary-buffer pair|

Five modules expose13 endpoints. The first two public modules and the following three-module delta have separate successful compilation, independent kernel-replay, and standard-axiom receipts. Unchanged modules were not rerun for the delta. Root reviewed contributed sources; independent review covers the root-authored original-splice and coupled interfaces.

An all-time construction still requires an actually attained source return, a compatible preserved upstream-prefix class, every physical port, and sustainable neutral and boundary-tile counters. The existence conjecture and the orbit of196 remain unresolved.

## Repository gate

The unchanged `python3 tools/verify.py --changed 12b6a798391731dca1ed36f84b4dff95724891a5` gate passed:5 changed module builds,5 fresh official `lean4checker` replays, and13 standard-axiom audits. No changed module reused an earlier official replay. Wall time60.978 seconds, peak child RSS600972KiB, one CPU,8GiB address-space limit. Root-authored `Original` and `Coupled` received an independent source review; the existing staging receipts were not rerun for that review.
