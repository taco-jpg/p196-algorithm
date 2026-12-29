# Six alternating carry sums on the ordinary 196 orbit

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

The [first 150-second attempt](evidence/FiveWeights-1/result.log) timed out with no compiler diagnostic. Its source is retained alongside the log. The same proof passed the [longer strict check, replay and six imported audits](evidence/FiveWeights.log). Append FiveWeights to the loop below, using the same imports as CarryMemory. This is the checked successor to the proposed FiveWeights file in the earlier pending snapshot. The other two proposals in that snapshot remain unverified at this revision.

## Verification

Base commit `24312e308a8bac32b6d3105f1531c98e688690c3`. Shared matching objects for the two imports and their dependencies were read only. With Lean 4.19.0, prepare the pinned imports in the base tree via `cd lean && lake build P196.Foundations.LychrelDigitSums P196.PaperMod11.Words` if they are unavailable. In a separate directory put each `.lean.in` file under its name without the final `.in`. Place the checker pinned in the manifest on PATH. Use the current directory and that base build directory as LEAN_PATH. Run the following with LEAN_NUM_THREADS=1.

```sh
for module in Alternating121 CarryMemory
do
  lean -DwarningAsError=true -DElab.async=false -j1 -o "$module.olean" "$module.lean"
  lean4checker "$module"
  lean -DwarningAsError=true -DElab.async=false -j1 "${module}Audit.lean"
done
```

The [first log](evidence/Alternating121.log) and [second log](evidence/CarryMemory.log) record actual commands, timings, identities, exits and all imported axiom outputs. Both checked on the first proof attempt. All 16 public theorems have only the standard axioms listed in the manifest. Original replayed objects are preserved as Base64-encoded gzip files under evidence. Decode with `base64 -d < file.olean.gz.b64 | gzip -dc > file.olean` and verify the resulting hash before reuse.

