> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `126967e788dd32598dbf63c6974dee38640b2a04` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/126967e788dd32598dbf63c6974dee38640b2a04/research/checkpoints/canonical-alternating-121/continuation-r627/README.md).

# Exact no-carry feasibility and an obstruction to scalar induction

**LEAN CHECKED: 5 modules, 26 public endpoints. P196 remains UNDECIDED.**

This continues the [released PR527 handoff](https://github.com/taco-jpg/p196-algorithm/tree/4dbdcaf783377ac5e3a45e864d706387ca31a257/research/checkpoints/canonical-alternating-121/handoff). The two earlier low-branch drafts are completed here with small tactic repairs. The new results are a quantifier-free characterization, a universal obstruction to a specified class of inductive invariants, and an all-time applicability theorem combining the scalar test with the existing eight-row filter. No additional large orbit prefix was computed or claimed as a proof of the conjecture.

## 1. Exact feasibility at every width and both digit sums

Index the decimal digits from the units end. For a positive canonical input, write

\[
S=\sum_i d_i,\qquad A=\sum_i(-1)^i d_i,\qquad
E=(S+A)/2,\quad F=(S-A)/2.
\]

Here E and F are the masses in the even and odd positions. A no-carry input satisfies `d_i + d_(L-1-i) <= 9` in every column. Its next ordinary reverse-and-add step is a palindrome by the original `DecimalDigits.step_palindrome_iff`.

There exists a **positive canonical input** of prescribed width L, digit sum S and alternating sum A in this branch if and only if L is positive, E and F are nonnegative integers, and the following conditions hold:

| Width | Exact capacity and leading-digit conditions |
| --- | --- |
| L even | `2(E+F) <= 9L` and `F > 0` |
| L odd | `4E <= 9(L+1)`, `4F <= 9(L-1)` and `E > 0` |

Equivalently, the odd-width capacities are `E <= floor(9(L+1)/4)` and `F <= floor(9(L-1)/4)`. These bounds include the middle digit's capacity four. The positivity condition is in the parity class containing the most significant digit. Width zero is excluded, and width one is included correctly.

[LowTotals.lean.in](LowTotals.lean.in) proves necessity for every width. [LowConstruct.lean.in](LowConstruct.lean.in) constructs a witness for every admissible triple. Stripping two outside digits swaps the parity classes of the interior; enclosing the interior with a pair of total at most nine preserves the no-carry property. The construction fills the leading side first, so positive mass in the required parity yields a strictly positive leading digit. It does not assume a fixed upper bound on width.

The main endpoint is `Canonical121.low_possible_iff`. Its right-hand side contains an actual natural number n, its original `DecimalDigits.Canonical` representation, the prescribed two sums, all no-carry inequalities, and `Lychrel196.Palindrome (Lychrel196.step n)`.

[LowScalar.lean.in](LowScalar.lean.in) eliminates the existential E and F. `ScalarLow L S A` requires `-S <= A <= S` and `(S+A) % 2 = 0`, followed by:

- even L: `2S <= 9L` and `A < S`;
- odd L: `2(S+A) <= 9(L+1)`, `2(S-A) <= 9(L-1)` and `-S < A`.

`lowPossible_iff_scalar` and `scalar_low_iff` prove equivalence, including all integer casts and natural-number subtraction boundaries. Passing this test means that a matching input exists; it does not establish that the actual arrangement of a particular input is carry-free.

## 2. A universal obstruction to scalar-only inductive safety

[ScalarObstruction.lean.in](ScalarObstruction.lean.in) proves a statement about **every candidate invariant**, not just a bounded orbit computation.

The exact witnesses are:

| Observation | Actual ninth iterate of 196 | Comparison input |
| --- | ---: | ---: |
| Input | 10755470 | 10971092 |
| Canonical width | 8 | 8 |
| Digit sum | 29 | 29 |
| Units-positive alternating sum | -11 | -11 |
| Residue modulo 1331 | 990 | 990 |
| Next ordinary step | 18211171 | 39988993 |
| Next step is a palindrome | No | Yes |

The comparison input has pair sums `[3,9,9,8,8,9,9,3]`. Every one is at most nine. The literal input has pair sums `[1,7,11,10,10,11,7,1]`.

Let P(t,n) be any predicate satisfying all three properties:

1. `P(0,196)`.
2. `P(t,n)` implies `P(t+1,step(n))` for every t and n.
3. At a fixed t, membership depends only on canonical width, digit sum, alternating sum and n modulo 1331.

Then `scalar_closed_contains_palindrome` proves **`P(10,39988993)`**. Induction first puts the literal ninth iterate in P. Equality of the four observations puts the comparison input in P at the same time. Closure under the original step puts its palindromic successor in P.

Consequently, `no_time_dependent_scalar_invariant` proves that no such P can exclude every palindrome. Arbitrary dependence on the time t is allowed. `no_scalar_invariant` is the time-independent corollary. All predicates, states and transition times in these statements are unrestricted; the finite witness is used to prove a universal impossibility statement.

This does **not** put 39988993 on the actual orbit of 196. It rules out invariants that identify all inputs sharing exactly those observations and that are closed under every original transition from an admitted state. An invariant retaining additional digit, carry or history information is outside this obstruction. In particular, the complete eight-row observation is not reduced to those four scalars by this theorem. The theorem starts from `P(0,196)`; a scalar invariant introduced only after a separately handled finite prefix is not ruled out by this particular time-9 witness.

## 3. Uniform application with the existing eight-row filter

[LowEight.lean.in](LowEight.lean.in) reuses the exact prior `EightFilter` module and its original dependencies. For every `s >= 2` and every actual eight-row track, a palindrome at time `s+9` implies

```
ScalarLow (W 8) (digitSum (orbit 196 (s+8))) (tailAlt W K)
  OR EightTest W K U.
```

This is `actual196_scalar_or_eight`. `actual196_reject_scalar_and_eight` excludes a hit whenever both tests fail. `actual196_late_hit_observations` supplies the actual observation window for any hypothetical hit at **any `t >= 11`**, without a finite upper bound or a first-hit assumption.

No theorem here proves that the two tests fail at every time. The remaining all-time P196 obligation is not discharged. The scalar obstruction shows why the exact scalar characterization alone cannot supply the missing inductive safety certificate.

## Verification and provenance

All five final sources compiled with Lean **4.19.0**, commit `6caaee842e94`, using:

```sh
lean -DwarningAsError=true -DElab.async=false -j1 -o Module.olean Module.lean
lean4checker Module
lean -DwarningAsError=true -DElab.async=false -j1 ModuleAudit.lean
```

Each new object passed default-mode kernel replay and a separate imported theorem-type/axiom audit. The object hashes stayed unchanged during replay and audit. All 26 public endpoints have axiom sets contained in `propext`, `Classical.choice`, and `Quot.sound`; three endpoints use no axioms. There are no admitted proofs or kernel-bypassing decision procedures in the final sources.

| Module | Audited public endpoints | Status |
| --- | ---: | --- |
| LowTotals | 4 | Compile, replay, imported audit passed |
| LowConstruct | 5 | Compile, replay, imported audit passed |
| LowScalar | 4 | Compile, replay, imported audit passed |
| ScalarObstruction | 10 | Compile, replay, imported audit passed |
| LowEight | 3 | Compile, replay, imported audit passed |

[manifest.json](manifest.json) records every source and object hash and every endpoint's actual axiom set. [evidence](evidence) preserves original compiler outputs, actual exit receipts, replay logs and full imported theorem types. Compiler timing was not captured for the five new modules and is explicitly null; no timing was invented. Replay and audit timings were captured by the runner. The checker executable hash is recorded in each module receipt.

All 22 required prior modules are supplied as unchanged source copies under [imports](imports). Their source and object hashes agree with [previous-manifest.json](previous-manifest.json), the original PR527 manifest. Seven objects were reused read-only from an existing verified cache, four were recovered from the prior compressed objects, and eleven unavailable objects were rebuilt from their pinned sources. **All eleven rebuilt object hashes exactly matched the original published hashes.** The restoration commands and exits are in `evidence/import-restoration`; no old result is counted among the 26 new checked endpoints.

The nine endpoints in LowTotals and LowConstruct complete the earlier unverified drafts. The principal repairs were a beta-reduction before rewriting the reflected index and a complete simplification before cancelling a natural subtraction. [history](history) preserves the unsuccessful source attempts and diagnostics, plus the first checked obstruction version before the stronger constructive membership endpoint was added.

## Reproduction

The complete source closure is included. With Lean 4.19.0 and Lean4Checker installed, run:

```sh
python3 reproduce.py --lean /path/to/lean --checker /path/to/lean4checker
```

An optional `--reuse-dir /path/to/objects` reuses only objects whose hashes match the pinned original hashes. Otherwise the prior modules are rebuilt in dependency order. The five new modules are always compiled from their provided sources before replay and imported audit. The script checks object hashes against the recorded acceptance. `--check-only` validates packet/source/object identities without invoking Lean. It writes only to its newly created temporary working directory unless `--work` explicitly supplies another destination.

The packaged reproducer was also executed in a fresh directory with the pinned prior objects supplied through `--reuse-dir`. All 15 stages (5 source compilations, 5 default kernel replays and 5 imported audits) exited zero. The five regenerated object hashes were identical to the first accepted objects. Full commands, timings and logs are under [evidence/fresh-reproduction](evidence/fresh-reproduction).

This packet is a frozen continuation for the existing PR527. It does not activate new registry entries and does not claim a full-repository catalog, preservation, reference or active-build gate result.
