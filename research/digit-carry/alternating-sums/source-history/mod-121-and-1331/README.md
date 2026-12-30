> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `126967e788dd32598dbf63c6974dee38640b2a04` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/126967e788dd32598dbf63c6974dee38640b2a04/research/checkpoints/canonical-alternating-121/README.md).

# Signed carry sums and the residue modulo 121 and 1331 on the ordinary 196 orbit

**Lean checked. P196 remains undecided.** These independent modules are outside the active build and are ready for review. All paths in the verification record are relative to the isolated compiler directory. Use the exact source and object hashes in [the manifest](evidence/manifest.json).

## Scope

For six consecutive input rows, let W(i) be the canonical decimal width and K(i) the integer c₁ − c₂ + c₃ − … of all outgoing carries from the units end. Include the final carry even on growth. Use two integers O and E initialized to zero. On each row replace O by twice its old value for odd W and by zero for even W. Replace E by twice its old value for even W and by zero for odd W. Then subtract 11 K from **each**.

* [Alternating121](Alternating121.lean.in) proves the exact signed carry balance and ordinary reflection law modulo 121. For 11 dividing n and A the alternating sum of its digits, step n is congruent to 2 A for odd width and 2(n − A) for even width.
* [CarryMemory](CarryMemory.lean.in) proves that every such six-row window includes both width parities. Each register has therefore discarded its initial value. For any starting integer divisible by 11 admitting this window, O gives the **exact** final alternating digit sum and O − E gives the ordinary final integer modulo 121. Only the six width parities and carry sums enter the two recursions.
* `Canonical121.actual196_window` supplies a window at every orbit time. `Canonical121.actual196_memory` applies to **every** observation starting at s ≥ 3 and every canonical representation at time s + 6. It uses 11 dividing the third iterate and preservation under ordinary addition. There is no palindrome or fixed-width assumption.

The recurrences use only six scalar measurements, without reconstructing full words. No density estimate, claim of minimal window length, or global exclusion is made.

## Even-width overflow test and code sign

[EvenHit](EvenHit.lean.in) adds seven theorems, checked on their first attempt. For any input `q,L`, `code_sign` identifies the reversed incoming code modulo 11 as K times the alternating sign of the **output** width. The exact `code_alt` precedes reduction modulo 11. For a full `Profile q d L`, `profile_signed` expresses K as the negative alternating sum of the full binary core. Even width therefore forces K to vanish as an integer.

For the same window starting at s ≥ 3, suppose the last input and the endpoint at s+6 have the same even width. If the endpoint overflows to a palindrome, `actual196_even_filter` proves all three requirements together.

1. K(5) must be exactly zero.
2. E after **only the first five rows** must be zero modulo 121.
3. The endpoint's alternating digit sum must be exactly zero.

This uses the already checked divisibility of the endpoint in [the even-width gap theorem](https://github.com/taco-jpg/p196-algorithm/commit/87a23d2c7ad99e94b36859b6b467bb1bcbb070e1) and its [profile provider](https://github.com/taco-jpg/p196-algorithm/commit/6f1f09910515d74116577088beb8ae2c4bbd231b). The exact sign theorem imports [the temporal carry code](https://github.com/taco-jpg/p196-algorithm/commit/19408900cdc248b5138bd97c76dac102623e3109). The three source and object pins are in the manifest. Retrieve these original objects at the listed module paths in LEAN_PATH, then append EvenHit to the verification loop below. See [its log](evidence/EvenHit.log) for the independent object replay and imported axiom audit. There is no exclusion of odd width, growing parents or all even profiles.

## Exact reduction to five signed observations

[FiveWeights](FiveWeights.lean.in) removes the last observation from the residue calculation. Put T = 0. For i from 0 through 4, replace T by K(i) plus twice its old value if W(i+1) = W(i), and by K(i) otherwise. Width equality is equivalent here to equality of the two parities, proved in `width_change`. The first update always yields K(0).

Theorem `actual196_five` gives the ordinary iterate at s+6 modulo 121 as 22 T times the sign (−1) raised to W(5). Thus 121 divides it **exactly when 11 divides T**. The sign and K(5) are unnecessary for divisibility. Theorem `oldest_contribution` shows how truncation of K(0) changes T. Its contribution is 16 K(0) when W(1) through W(5) have the same parity, and zero otherwise.

The [first 150-second attempt](evidence/FiveWeights-1/result.log) timed out with no compiler diagnostic. Its source is retained alongside the log. The same proof passed the [longer strict check, replay and six imported audits](evidence/FiveWeights.log). Append FiveWeights to the loop below, using the same imports as CarryMemory. This is the checked successor to the proposed FiveWeights file in the earlier pending snapshot. The two remaining proposals were checked below.

## Width-dependent memory and an even overflow criterion

[AdaptiveWidth](AdaptiveWidth.lean.in) treats every actual window starting at s ≥ 2. Use the canonical inputs at s through s+r. For each i from 0 to r−1 take the current signed sum K(i) and the two widths W(i), W(i+1). Initialize X to zero, then set

```
X ← (−1)^W(i+1) · 22 · K(i) + (2X if W(i+1) = W(i) else 0).
```

Let a be the outer column sum of the input at s+r. As soon as r + lowerPotential(a) > 4, `actual196_adaptive` gives W(0) < W(r) and X congruent to the ordinary iterate at s+r+1 modulo 121. The proof sums the checked lower potential inequality over this very window. Growth at least once erases the unknown initial value. Only the signed observations **strictly before** the final input occur in X. The first attempt failed during rewriting in [erase_initial](evidence/AdaptiveWidth-1/result.log). See the [successful run](evidence/AdaptiveWidth.log).

[ThreeTerms](ThreeTerms.lean.in) takes r=3 when a=5. Keep K(2), add 2K(1) if W(3)=W(2), and add 4K(0) only when W(3)=W(2)=W(1). Call this sum T. Theorem `head_five_iff` gives x(s+4) ≡ (−1)^W(3) · 22 T modulo 121. Divisibility by 121 is equivalent to T ≡ 0 modulo 11. Theorem `actual196_even_three` then requires W(0) < W(3) and 11 dividing T for **any** palindrome at s+5 reached through overflow at s+4 with W(3)=W(4) even. It infers a=5 using the existing whole profile. [First diagnostic](evidence/ThreeTerms-1/result.log) and [successful verification](evidence/ThreeTerms.log) are retained.

## What goes wrong under truncation

* [SharpWindow](SharpWindow.lean.in) gives a general impossibility theorem. Positive seeds 1004509 and 1005499 are divisible by 11, match the 196 iterate at time 8 modulo 99, avoid palindromes through six steps, and have the same six widths and the same last five signed sums. The residues after six steps are 99 and 0. No function of those shared observations can even decide divisibility by 121 for all such seeds. [Checked on the first attempt](evidence/SharpWindow.log). No orbit membership is assumed for these two seeds.
* [CriticalMemory](CriticalMemory.lean.in) treats the actual 196 orbit. When W(1)=W(5) is even, the correction to 22 times the shortened weight is 16 times the actual second iterate modulo 121. At s=260 these widths are both 116. The actual residue at 266 is **44**, while deleting K(0) yields **77**. The theorem refutes that deletion on the orbit. It leaves open what another decoder could recover. The intermediate decimal anchors use kernel reduction in blocks of twenty. [First diagnostic](evidence/CriticalMemory-1/result.log) and [successful verification](evidence/CriticalMemory.log) are retained.

## Two observation lengths for modulus 1331

[FirstMoment](FirstMoment.lean.in) assigns position j of the reversed incoming carry word weight j(−1)^j. Its index zero is the units end of that reversed code. In physical coordinates, the weight of the carry at cut c is (M−1−c)(−1)^(M−1−c) where M is the output width. Thus the last carry on growth contributes to K and has weight zero in the moment U. Theorem `value_moment` expands arbitrary decimal coefficients modulo 121. It gives the code residue as (−1)^M K − 11U. Substituting in #518’s checked row identity gives the following update modulo 1331.

```
Y ← (2Y if the width stays fixed else 11Y) − 99 · ((−1)^M K − 11U).
```

[TwoDepths](TwoDepths.lean.in) starts Y at zero on a window beginning at any s≥2. Take K on rows 0 through r−1 and U modulo 11 only on rows cut through r−1. Supply zero for every earlier U. Once r + lowerPotential(a) > 8 and r + lowerPotential(a) > 4 + cut, **the output equals the ordinary iterate x(s+r+1) modulo 1331**. Here a is the outer column sum of x(s+r). The old state is forgotten after two width increments. All the omitted first moments are forgotten after just one increment from the cut. The proof of `prefix_precision` keeps each of the three congruences at its actual width threshold.

* `actual196_nine_five` uses r=9, cut=4 for **all** widths, with no assumption about a.
* `actual196_seven_three` uses r=7, cut=4 when a=5.

Both modules passed on the first attempt. See the [first moment log](evidence/FirstMoment.log) and [two-depth log](evidence/TwoDepths.log). These are sufficient observation lengths. Minimality remains open.

## A rejection test from eight previous rows

[OddMoment](OddMoment.lean.in) proves a new restriction on the value after overflow to a palindrome. Let x have odd width L and alternating digit sum A. When every mirrored sum is zero or eleven, **step(x) ≡ (2 − 11(L−1)) A modulo 1331**. Twice the signed first moment of a symmetric word of odd width equals L−1 times its alternating sum. Scaling the modulo 121 expansion by eleven gives the claimed extra digit of precision. No orbit or minimum width is assumed in this identity. [Compiler, replay and axiom log](evidence/OddMoment.log).

[EightFilter](EightFilter.lean.in) applies this identity to the actual 196 orbit. At time t=s+8, s≥2, count rows from s. The predicate `EightTest W K U` reads nine widths W(0)…W(8), eight signed sums K(0)…K(7) and only four first moments U(4)…U(7) modulo 11. It reads **no digit or carry from row 8**.

1. Require W(7)=W(8), W(0)+1 < W(7) and W(4) < W(7).
2. For even W(7), require K(7)=0 and the seven-row signed residue at t to be zero modulo 121.
3. For odd W(7), use the last six signed sums and their width parities to compute A at t. Require the eight-row residue at t+1 to agree with (2 − 11(W(7)−1)) A modulo 1331.

The theorem `actual196_exceptional_eight` proves necessity for the 0/11 alternative. The checked [previous_zero](https://github.com/taco-jpg/p196-algorithm/blob/1b1ab0a81b18da773300dfebfc8fc62e134833f5/research/checkpoints/direct196-overflow-binary-code/P196/Direct196Overflow/BinaryFrontier.lean.txt) recovers the preceding width and absence of growth from the outer sum 11. The existing profile forces outer sum 5 at t−1. This permits a shorter window even though the filter has no assumption of growth or of a profile.

By `actual196_reject_eight`, if the predicate fails then **palindrome at t+1 is equivalent to every pair sum at t being at most nine**. The test can also pass without giving any conclusion. This leaves both the times passing the test and the no-carry case unresolved. [First-attempt verification](evidence/EightFilter.log). The extra imports are the original [StrideCounts](https://github.com/taco-jpg/p196-algorithm/tree/6f1f09910515d74116577088beb8ae2c4bbd231b/research/checkpoints/direct196-global-overflow-carry) and [BinaryCode, BinaryOrbit, BinaryFrontier](https://github.com/taco-jpg/p196-algorithm/tree/1b1ab0a81b18da773300dfebfc8fc62e134833f5/research/checkpoints/direct196-overflow-binary-code) objects. All four source and object hashes matched the listed providers before use.

## Verification

Base commit `24312e308a8bac32b6d3105f1531c98e688690c3`. Shared matching objects for the two imports and their dependencies were read only. With Lean 4.19.0, prepare the pinned imports in the base tree via `cd lean && lake build P196.Foundations.LychrelDigitSums P196.PaperMod11.Words` if they are unavailable. In a separate directory put each `.lean.in` file under its name without the final `.in`. Place the checker pinned in the manifest on PATH. Use the current directory and that base build directory as LEAN_PATH. Run the following with LEAN_NUM_THREADS=1.

```sh
for module in Alternating121 CarryMemory EvenHit FiveWeights AdaptiveWidth ThreeTerms SharpWindow CriticalMemory FirstMoment TwoDepths OddMoment EightFilter
do
  lean -DwarningAsError=true -DElab.async=false -j1 -o "$module.olean" "$module.lean"
  lean4checker "$module"
  lean -DwarningAsError=true -DElab.async=false -j1 "${module}Audit.lean"
done
```

The [first log](evidence/Alternating121.log) and [second log](evidence/CarryMemory.log) record actual commands, timings, identities, exits and all imported axiom outputs. Both checked on the first proof attempt. All 67 public theorems in the twelve modules have only standard axioms, individually listed in the manifest. The manifest includes object hashes for every module. The first six modules also have compressed objects under evidence for use by other proofs. Decode with `base64 -d < file.olean.gz.b64 | gzip -dc > file.olean` and verify the resulting hash before reuse.

