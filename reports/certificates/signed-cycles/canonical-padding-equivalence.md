# REPORT_208 section6: exact signed padding and canonical certificate equivalence

## Source coverage and hypotheses

This package converts the entire written theorem cluster in section6 of `reports/certificates/return-guards/satisfiability-and-thresholds-paper.md`: the two normalizer identities, full padding covariance, unique maximal canonical stripping, reduction of signed links to original trimming links, preservation of both cyclic gains, exact same-period equivalence with the unchanged original checker, and the obstruction for canonical interfaces of length at most2.

The original state type is `Agent109.Cert.State`. A state consists of the complementary outer phase `c` and the three finite coefficient words `B,A,C`. `Legal` means the original `Phase c` condition, namely `1<=c<=17` with `c!=9`, together with the original coefficient bound18 on all three words. The complementary letter is `d=18-c`. Neither center symmetry nor ordinary numeric realizability is imposed on the covariance or canonical decomposition. The original definitions of `data`, `norm`, `Br`, `Ar`, `Cr`, `StepPal`, `State`, `Link`, `LocalOK`, `Certificate` and `check` remain unchanged.

`Vector` has four natural coordinates `b,a,r,k`. Its literal action is

```
pad (b,a,r,k) (c,B,A,C)
  = (c, B ++ c^b, c^a ++ A ++ d^r, d^k ++ C ++ d^k).
```

The raw successor `raw` is precisely the original next phase and the original three raw blocks. No new carry rule, guessed clock or assumed raw-state law is introduced.

## The two exact normalizer identities

`stable_prefix` proves the source's identity(B), with the original `norm` and `kOf`:

```
norm (x^m ++ W) (kOf x)
  = ((tOf x)^m ++ (norm W (kOf x)).1, (norm W (kOf x)).2).
```

It holds for every coefficient `x<=18`, arbitrary finite word and every natural padding count, including0. Its proof reuses the already checked stable-run normalization theorem.

`entrance x e` is the source's first run digit `x+e-10*kOf x`. `augmented_suffix` proves identity(A): appending `m` copies of a bounded nonneutral coefficient to a bounded word and then its final entrance digit is exactly the original augmented word followed by `m` stable digits. The incoming carry is an arbitrary bit. The proof treats zero padding and the nonempty run separately and uses the actual final carry produced by `norm`.

## Full raw-state covariance

`padding_gamma` proves that padding does not change the actual terminal carry. The terminal block is the original normalization of the reversed exterior; a padded exterior suffix becomes a stable prefix in that reversed word, so `stable_prefix` applies directly.

`word_padding` is an exact identity of the full original template words, including both reflected copies of every finite arm and both mirrored runs. It shifts the outer run parameter by `b+a` and the inner parameter by `r+k`.

`raw_step` is the established actual `stepWord_template` theorem expressed in the unchanged state type. It uses the two protected letters in each run and the actual terminal carry. Combining this exact step theorem with `word_padding` and carry preservation yields `padding_raw_word`, an equality of entire returned words.

To recover each raw block, `raw_lengths` imports the existing exact exterior, interface and center length formulas. Those formulas and the four padding lengths prove that corresponding returned finite blocks have equal lengths. `template_blocks_injective` then cancels literal prefixes of equal length in the full word equality. Its proof extracts all three finite blocks, so `padding_raw` establishes the complete source equation

```
raw (pad z s) = pad z (raw s).
```

The target padding uses the successor phase because it is literally applied to `raw s`. This argument includes both overflow cases through the original `stepWord_template` theorem; it does not assume an arm-by-arm padding equation.

`padding_safety` proves the exact `StepPal` equivalence. It reuses the stronger existing theorem that every legal bounded complementary template already fails `StepPal`, including the padded template. This has exactly the paper's hypotheses and requires no symmetry or realizability premise. `full_padding_covariance` packages raw-state equality, terminal-carry equality and safety equivalence together.

## Computable maximal stripping and uniqueness

`prefixStrip` computes the number of initial copies of a chosen symbol and the remaining word. `PrefixReduced` says the remaining head is not that symbol. Its decomposition, reducedness and uniqueness are proved by recursion, including the empty word. Suffix stripping is the same construction on the reverse. `SuffixReduced` states that the last symbol differs from the stripped letter whenever the word is nonempty.

`interfaceStrip c d` first removes the maximal `c` prefix, then the maximal `d` suffix. The resulting core is reduced at both ends. When `c!=d`, appending copies of `d` cannot create a new removable `c` prefix. This proves the unique three-part decomposition and the exact additive count law under two-sided padding. Empty interface cores are included. For legal complementary phases, distinctness follows from `c!=9` rather than becoming an extra final hypothesis.

`Center` supplies an executable equal-layer stripping algorithm for an arbitrary symbol type with decidable equality. `centerPeel` removes the two endpoints only when both equal the chosen letter and at least two entries exist. `centerStrip` repeats this operation with sufficient length fuel. Its proved output reconstructs the input exactly and is reduced. The stopping condition is exactly an empty core, a singleton core, or a nontrivial core with at least one endpoint different from the removed letter. In particular, one central copy is retained for an odd all-constant center.

`center_decomposition_unique` proves that two decompositions with reduced cores have identical counts and identical cores. `center_strip_pad` shows that padding adds exactly to the removed count and leaves the core unchanged. The length identity, maximal-count statement and inherited membership/boundedness are also proved.

`canonical` applies these three algorithms to the original state, and `reserve` records the four removed counts. The central public results are:

- `canonical_decomposition`: `s = pad (reserve s) (canonical s)`;
- `canonical_reduced` and `canonical_legal`: the result is maximally reduced and retains every phase/boundedness condition;
- `canonical_unique`: any reduced-core decomposition has exactly this core and vector;
- `canonical_padding` and `reserve_padding`: arbitrary nonnegative padding leaves the core fixed and adds its vector to the reserve;
- `canonical_idempotent`: canonicalization fixes its own output and its reserve is zero;
- `canonical_gamma`, `canonical_safety` and `canonical_word`: the actual clock, safety predicate and exact template reparameterization are preserved.

The generic list algorithms are used to prove these concrete original-state results. Canonical laws are conclusions of executable stripping, not premises given to the cycle theorem.

## Literal signed links and the derived balance equation

`SignedLink s t p q` is precisely

```
pad p (raw s) = pad q t.
```

Both padding vectors have natural entries; their difference is allowed to be signed. The source's outer and inner gains are defined with integer arithmetic:

```
signedG = gam s - 2 + q.b + q.a - p.b - p.a
signedH = gam s - 2 + q.r + q.k - p.r - p.k.
```

`trim s` is the actually computed reserve of `raw (canonical s)`. Applying canonicalization to the literal signed-link equality and using proved covariance forces the successor core to be `canonical t`. Thus `signed_core_equation` proves

```
raw (canonical s) = pad (trim s) (canonical t).
```

This is an original nonnegative trimming link. Applying `reserve` to the same equality proves `signed_padding_balance`, the full four-coordinate equation

```
p + reserve s + trim s = q + reserve t.
```

Consequently, if the outer and inner reserves are the corresponding two-coordinate sums, `signed_gain_coboundary` derives

```
signedG = original_core_gainG + outerReserve s - outerReserve t
signedH = original_core_gainH + innerReserve s - innerReserve t.
```

The terminal carry used in the core gain equals the source carry by `canonical_gamma`. `signed_structural_local` extracts all eight original structural clauses: phase, three coefficient bounds, successor phase and all three exact block equations. No desired gain recurrence, trimming law or clock identity is substituted as a hypothesis.

## Exact cycles and the unchanged original checker

`SignedCycle` records a displayed period and the finite-range state and padding data. `SignedValid` requires a positive period, legal states and each literal signed link, with the last link returning to index0. Values outside the displayed index range are irrelevant. Safety is derived from legality using the existing theorem.

`canonicalCertificate` constructs exactly one canonical state and exactly one nonnegative trimming link for each displayed phase. Its period is proved equal to the input period, with no multiplication or shortening. `canonicalCertificate_structural` establishes the original structural checker conditions.

`canonical_totalG` and `canonical_totalH` sum the derived coboundaries around the actual cyclic indices, including the final-to-initial edge. Each reserve difference telescopes to zero. The original certificate's two total gains therefore equal the source signed totals exactly.

Given nonnegative signed totals, `signed_to_original` invokes the already checked original lower-bound synthesis theorem. It returns a certificate accepted by the unchanged original Boolean `check`, with the same period, exactly the canonical source states, and exactly both signed gains. All canonical states are still reduced. `canonical_acceptance_iff` also proves necessity of those two gain inequalities for an accepted certificate preserving the displayed canonical states and gains.

For the reverse direction, `originalSigned` keeps the original states and period, sets every left padding vector to zero and uses the original trimming coordinates on the right. `original_signed_link` derives its literal equality from the original structural clauses. `original_signed_totals` proves exact equality with both original gains. `original_to_signed` includes nonnegativity from original checker soundness.

`signed_padding_equivalence P` therefore proves exact existence equivalence for every displayed period `P`, including the automatically impossible empty-period case. It relates a legal signed cycle with nonnegative totals to a certificate accepted by the unchanged original checker at precisely `P`.

`normalized_clock` proves equality of the entire overflow sum. `normalized_phase_safety` proves equality of the actual terminal carry and equivalence of `StepPal` separately at every phase. Thus preservation is stronger than equality only after summing gains.

## Canonical interface obstruction

`original_canonical_normalization` applies both adapters to an arbitrary accepted original certificate. It constructs another accepted original certificate with the same period, canonical states and equal gains. There is no assumption that the original trims were maximal.

The existing `Agent208.Interface.checked_has_wide_interface` theorem applies to this newly constructed accepted certificate. `original_canonical_interface` concludes that some canonically stripped interface has length at least3. `signed_canonical_interface` gives the corresponding direct conclusion for a signed cycle with nonnegative totals. Padding a shorter interface with neighboring bulk letters therefore cannot bypass the existing cap2 exclusion.

## Scope and verification

The equivalence covers fixed complementary phase order and exactly the displayed four-coordinate padding relation. It does not classify band swaps, disappearance of protected runs, phase9 carry relays or replacement of constant runs by periodic bulk words. It constructs no accepted cycle and supplies no decimal Lychrel witness. No finite simulation is reclassified as an all-time proof.

| Module | Source responsibility |
|---|---|
| `Carry` | Exact augmented-suffix and stable-prefix normalizer identities |
| `Padding` | Original-state padding, literal template reparameterization, carry and safety |
| `Covariance` | Complete actual raw-state covariance from word equality and block lengths |
| `Strips` | Unique maximal exterior and distinct-letter interface stripping |
| `Center` | Unique computable equal-layer center stripping, exact stopping cases |
| `Canonical` | Unique vector/core of actual states and all covariance/legality consequences |
| `Links` | Literal signed-link descent, full balance and derived gain coboundaries |
| `Cycles` | Cyclic telescoping, original bound synthesis, both adapters and same-period equivalence |
| `Main` | Acceptance iff, clocks/safety, original normalization and canonical interface obstruction |

The registry contains nine modules and66 fully qualified endpoints, with root `P196.Certificates.Returns.SignedPadding.Main`. The package uses Lean4.19.0 and the existing standard-library-only repository. Its required gates are the repository verifier, endpoint axiom audit and independent `lean4checker` replay before publication. Only the repository's allowed logical axioms are permitted. The independent center helper was separately replayed by its author; the complete non-center chain is submitted for independent semantic review.
