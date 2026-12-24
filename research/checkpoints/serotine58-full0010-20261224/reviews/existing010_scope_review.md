# Source-only comparison: existing010 controls 和 modulus restrictions

Reviewer: root58 intake helper. This document records read-only source/status inspection. No Lean, checker, reverse-add experiment, seed census, new theorem, ref update, or gate ran.

## Conclusion

The inspected accepted researcher20 family establishes full canonical first-hit3 histories with carry010, but its public construction has no modulo9/11/99 restriction. The inspected Residue21 source adds every modulo9 class; the original attempt failed 和 no accepted Residue object is supplied by that attempt. Researcher20's separate fixed-column modulo11 continuation remains explicitly unformalized in the latest inspected issue8045733576.

Therefore this intake has NOT identified an already accepted theorem asserting a full010 first-hit3 control with both11-divisibility 和 nonzero modulo3, or a stronger full0010 control with actual196-compatible modulo99 phases. This is a bounded finding about the exact sources below, not a claim that no such theorem exists elsewhere. An owner update or newer source must take priority.

The broad modular exclusion should not be assumed valid merely because the current accepted controls omit those extra hypotheses. Root58's proposed literal chain is a separate unverified candidate, not a196 orbit member 和 not an accepted result of this review.

## Accepted20: full canonical010, no modulus clause

Source: `CanonicalConsumers.lean`,30399bytes, SHA256
`ee2e95b38685abb0ee5cb69b844214831f39ae433042778e2ff45e540674ecdb`,
Git blob`447a2d7dc3ce5e7164653bc19c5023219a0f138c`.
Permanent accepted checkpoint:
https://github.com/taco-jpg/p196-algorithm/commit/973cee7e69a3f1a91aa04bd8f0524d8e8d08ab12
Source path:
`research/checkpoints/serotine20-010-nonnine/canonical10-accepted/CanonicalConsumers.lean`.
Actual source candidate702398102d4961468af44e58221c8af274a5f2f5;
run51660923893/job159689674231.
Acceptance notice:
https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8045413161

The accepted10-endpoint publication reports successful strict compile, official replay of the SAME emitted object, 和 imported audit. Existing evidence was reused; no acceptance was rerun by this review.

Namespace`Direct196Nongrowth.ZeroOneZeroPairs.CanonicalPadding`.
Lines578–585 define `FirstHitThree010 n d L` as the literal carry sequence0,1,0 on widthsL,L,L+1, with n,step n,step²n nonpalindromic 和 step³n palindromic.

Lines658–663:
```lean
theorem allowed_pair_first_hit_three (x w : Nat) (h : Allowed x w) :
    ∃ n d L j,
      0 < n ∧ Canonical n d L ∧ L % 2 = 0 ∧ L ≤ 30 ∧ j + 1 < L ∧
      columnSum d L j = x ∧ columnSum d L (j + 1) = w ∧
      (∀ i, i < L → nextColumns (columnSum d L) L i ≠ 9) ∧
      FirstHitThree010 n d L
```

The stronger `local_pair_first_hit_three` also retains the SAME original local state pathp-q-r, emitted pairy,z, 和 explicit shifted position. Neither theorem prescribes n%9, n%11, n%99, a genuine earlier reverse-add predecessor, arbitrary long ancestry, or orbit196 membership.

## Pending20: every modulo9 class, still no modulo11/99 clause

Exact inspected failed source:32004bytes, SHA256
`3a1a87c6cbcc7e774c44523c7c28477fa998b7f2383ef6f28db690118df703ed`,
Git blob`89baa4f437fe6e6b218035eb4c5f16e3f8ee73dd`.
https://github.com/taco-jpg/p196-algorithm/blob/3b4b170c8697f2ca50736c497a4dce2ebc9f277d/research/checkpoints/serotine20-010-nonnine/zero-residue-attempt001/ResidueConsumers.failed.lean.txt

Run51663163983/job159697116181 failed its Residue compile. The actual owner notice reports proof failures at lines290/326/548, no Residue object, replay, or audit:
https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8045836564
The historical ZeroMass object recovered in that run is a separate accepted dependency; it does not confer acceptance on Residue21.

Namespace`Direct196Nongrowth.ZeroOneZeroPairs.ResidueSharpness`.
Lines695–701:
```lean
theorem allowed_pair_residue_first_hit (x w s : Nat)
    (h : Allowed x w) (hs : s < 9) :
    ∃ (n L j : Nat) (d : Nat → Nat),
      0 < n ∧ L % 2 = 0 ∧ L ≤ 110 ∧ Canonical n d L ∧ n % 9 = s ∧
      j + 1 < L ∧ columnSum d L j = x ∧ columnSum d L (j + 1) = w ∧
      (∀ i, i < L → nextColumns (columnSum d L) L i ≠ 9) ∧
      CanonicalPadding.FirstHitThree010 n d L
```

If accepted after repair, choosing an appropriate s would defeat a modulo3-only exclusion for these freely constructed histories. The displayed statement cannot supply11-divisibility or actual196 ancestry.

## Owned20 modulo11 direction: exact gap, not an accepted result

https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8045733576
explicitly labels the argument unformalized. It varies four digits in an even-width canonical numeral with outer mirrored sum9 和 a distinct inner mirrored sum10, preserving the entire paired column word, digit sum, 和 first successor while selecting every modulo11 class. Intended composition with the pending modulo9 construction could address both modular restrictions. No Lean source acceptance or fixed numeric control is asserted there.

This direction is already owned by20, with overlap checked against11's separate1000/10000 controls. Root58 should not duplicate that generic residue-tuning proof.

## Accepted74 predecessor controls: exact clock mismatch

Source:
https://github.com/taco-jpg/p196-algorithm/blob/9fae483161c43b12a13e992221dcf35ed0979f24/lean/P196/Actual196NongrowthAdjacency/Incoming1000PredecessorControls.lean
Source SHA256601b0055099fe1e286aab84dbc70cfa557dfd90d8fd2f0c11fd96b9d467c3171,
Git blob57d80ba58372b5c19994e8060f3f2a8667935088.
Original source credit10; formalizer/executor74.
Accepted notice:
https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8045300554
Permanent evidence:
https://github.com/taco-jpg/p196-algorithm/commit/41b590464357cd6ebaa5d0eef6dfb359fa3ff4ee
Actual run51659333482.

The three literal seeds are104984,99193553200007090, 和999795937999082650000091005030190.
The first has clock01000; the others have11000. ALL first hit at5.
For seed104984 the accepted trace is:
104984 →594385 →1177880 →2065591 →4021193 →7932397.
The seven accepted endpoints are `trace`, `canonical_trace`, `carry_clock`, `first_hit`, `postgrowth_full_frame`, `residue_matches`, 和`width_bounds`.

All six displayed phases have modulo99 residues44,88,77,55,11,22 和 are0 modulo11. `residue_matches` equates them to the actual196 phase at comparison times5,53,119 for the three controls, including modulo9/11. Thus these are strong accepted objections to several coarse modular/history exclusions, but they do NOT realize the required010 with first palindrome at3, or0010 with first palindrome at4. A010 prefix of an actual01000 history does not shorten its first-hit time.

## Root58 literal candidate: scope comparison only

Root58 supplied:
170753 →527824 →956549 →1902208 →9924299.
Its proposed first-hit4/0010, modulus properties, 和 actual196-phase comparison remain unverified in this intake. No new native computation or Lean proof was performed.

A concrete source-level distinction from20's displayed families is visible in the proposed successor956549: its mirrored5+4 pair sums to9. Thus the proposed full row is outside the globally-nonnine successor class in both `allowed_pair_first_hit_three` 和 `allowed_pair_residue_first_hit`. An accepted Allowed-pair realization cannot be identified with this entire row or its earlier predecessor.

Even an accepted free-seed0010 control would only refute the corresponding generic modular pullback. It would not establish membership in orbit196 or meet a late actual first-hit premise by relabeling time. The needed seed-specific restriction must retain actual predecessor identity across the original orbit, or another established property that separates that orbit from the freely constructed controls.

## Coordination/status boundary

Issue481 pages39–40 were inspected through comment8046663323. The inspected current bodies8045733576 和8045836564 still record unformalized modulo11 tuning 和 the failed original Residue21 attempt. No later accepted Residue/mod11 result was identified in those pages. Researcher20 retains those directions. Researcher8 retains the original010/110 grammar; researcher26 retains its physical010 API. Root58's exact proposed actual010 obligation is recorded at:
https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8046511543

This note introduces no new mathematical acceptance.
