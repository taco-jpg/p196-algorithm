> **English reading copy.** This is a translated presentation of [the preserved source](REPORT.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# X07 regeneration attempt — research checkpoint

**Status: UNDECIDED. No decimal Lychrel witness, all-time return, or Lean proof was found.**

Repository reference: `taco-jpg/p196-algorithm` at `9959500fc224934d808725feff52f5175b6bdf1d`.

## Concrete positive target

Let `B_r = P ++ W^r ++ S` be a decimal digit word of length `h`, read most significant first. Its complementary-double realization is

`N_r = (10^h - 1) * (value(B_r) + 1)`.

The synthesis asks for a fixed number `T` of genuine decimal reverse-addition steps which restores this template with `h -> h+d`. The first operation must overflow, so the modeled initial point is the zero-gap exit stage. A closed all-width identity, with nonpalindromic intermediate states, would supply the missing renewal.

## Exact arithmetic encoded

`renewal_bv.py` constrains each ordinary digit, both end lengths, every column carry, each actual reversal with its current length, all intermediate nonpalindrome guards, and the target. All quantities used in column arithmetic fit their bit widths: digits 0..9, carries 0..1, sums 0..19 in five bits. Two reference values of `r` share the unknown prefix, repeat word, suffix, and overflow clock.

The final `--pair-return` mode is broader than literal quotient renewal. It allows any legal digit split of the initial pairword, constrains the exact complete endpoint pairword, and requires actual digit mismatch at every phase including the endpoint. It does **not** require an odd coefficient or `q = 2 mod 9`. Equality of full pairwords suffices to identify the next ordinary integer; any positive finite-width solution would still need a separate uniform carry/insertion proof before it could establish an infinite orbit.

## Completed literal-return batch

`batch_results.jsonl` contains all **68** attempted cells. Each used two reference repeat counts, `r=3,4`, a six-second solver limit, and the literal endpoint constraints with `q = 2 mod 9`.

- Free end lengths: `(2,2)`, `(3,3)`, `(2,4)`, `(4,2)`.
- Repeat-word length `w=1,2,3`; exponent increment `d=w`.
- `T=8,11,12,16,20,24`, retaining `4*d <= T+3`.
- Results: **21 UNSAT, 47 UNKNOWN (timeout), 0 SAT**.

These statuses concern only the finite formulas submitted. In particular, they do not exclude templates which work only above a larger repeat-count threshold, different widths, different increment patterns, or another format. UNKNOWN is not UNSAT.

## Strongest final pairword case

The final relaxed model attempted `T=72`, `d=9`, a nine-digit repeat word, twenty-digit free prefix and suffix, reference counts `r=2,3`, and overflow clock `(1000)^18`. This matches eighteen added digits over the macrocycle. The solver was given sixty seconds, but the process terminated with **exit code 137 without a SAT/UNSAT result**. The cause of termination was not established; no mathematical exclusion follows. The exact command is below. No larger batch was started after this case.

Earlier pairword probes used stricter guards and different splitting constraints; they are described separately in `historical_pair_runs.json` and are not represented as outputs of the final relaxed implementation. The literal-return batch remains semantically reproducible by the current default mode.

## Separate attempted forward invariant

`prefix_invariant.cpp` synthesizes a universal safe set of five outer pair coefficients, allowing either unseen incoming carry at the inner cut. It exhaustively evaluates all `19^5 = 2,476,099` words, then removes any state with an unsafe successor or a successor already removed. Two guards were tried: an odd-coefficient guard, and the broader **actual normalized low/high digit mismatch** guard. Both resulting universal safe sets were empty. The latter guard correctly allows all-even pairwords when their actual output digits mismatch.

`check_prefix_model.py` independently checked the transition and mismatch formulas against **5,000** ordinary decimal integer additions. All checks passed. This controls the local implementation. An empty universal abstraction does not show that all actual trajectories become palindromes: actual interior carries are constrained and need not realize every abstract edge.

## Commands

```bash
python3 run_batch.py > batch_console.log
g++ -O3 -std=c++17 prefix_invariant.cpp -o prefix_invariant
./prefix_invariant 5
./prefix_invariant 5 exact
python3 check_prefix_model.py
python3 renewal_bv.py --T 72 --p 20 --s 20 --w 9 --r 2 --d 9 --pair-return --clock 100010001000100010001000100010001000100010001000100010001000100010001000 --timeout 60000
```

Python dependency: `z3-solver` 5.5.0. Source hashes and exact limits are recorded in `attempt_summary.json`. The runs were originally private; this publication preserves their exact outcomes.

## Remaining mathematical obligation

Supply one concrete complete pairword return with actual carry realization and a uniform insertion proof, or an independently proved repeatable quotient renewal. This attempt did not supply either. The existing theorem says neither of the two specified constructions restarts at the next guarded exit after either known return. It does not exclude indirect compositions through other return families. That precise scope was not changed here.
