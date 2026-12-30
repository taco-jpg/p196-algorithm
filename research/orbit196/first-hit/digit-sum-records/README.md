> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/actual196-mass-records/README.md).

# Decimal 196 and exact digit-sum transitions

Research checkpoint against main `24312e308a8bac32b6d3105f1531c98e688690c3`. These source copies are outside the active build. P196 remains open.

See the [stopped handoff and unverified OrbitCover draft](pending/README.md) for the remaining return obligation.

## Forward renewal by physical pair sums

`P196/MassRecords/Twin.lean.txt` starts a constructive certificate. For a pair of adjacent physical column sums x,y, `mark j x y` guarantees at least one sum of ten or more after j width-preserving additions. Both incoming carry bits beyond the two cells may be chosen independently at each step. The position of the pair may differ by phase.

`Cover q L` asks for a mark at each phase below the previously verified outer potential of q(0), hence at most four marks. `cover_stay` propagates Cover through **every width-preserving edge without another hypothesis**. `cover_high` then gives an actual high column. In particular the adjacent pair (3,15) pays all four phases, whereas (10,0) fails the second phase. This stage alone does not handle growth.

The final `logs/Twin-02` compile, replay and imported audit passed. All five theorems use at most propext and Quot.sound. The earlier arithmetic tactic failure is preserved in `logs/Twin-01`. The input is the unchanged Arithmetic module.

### The growing alignment

`P196/MassRecords/Shift.lean.txt` handles the complementary edge. After growth, the two adjacent sums at i+1 and i+2 are determined by the triple at i,i+1,i+2 and the two exterior bits. The function `cross` accounts for the shift. `launch` computes the interior carries and requires a mark for all exterior bits. The old physical triple (10,6,14) supplies all four phases, for example.

`Reset q L` requires one successful launch per phase below the potential of 1 + (q(0) mod 10), the actual outer sum after growth. The source word alone determines this test. `cover_grow` obtains Cover from Reset on a growing edge. Combining both branches, `cover_step` preserves Cover whenever a growing source satisfies Reset. A universal supply of those triples has yet to be proved.

`logs/Shift-01` passed strict compile, official replay and imported audit, with at most propext and Quot.sound. Input Twin is unchanged.

## Strongest global criterion

In `P196/MassRecords/Arithmetic.lean.txt`, `conjecture_iff_mass_gap` proves exactly

```lean
Decimal196Conjecture ↔ ∀ t, 100 ≤ t → mass (t+1) + 9 ≤ 2 * mass t
```

Here `mass t` is the ordinary decimal digit sum of the literal iterate of 196. The equivalent disproof criterion `not_conjecture_iff_doubling` is the existence of even one exact digit-sum doubling at a source t ≥ 100. No such doubling is exhibited. The infinite inequality is open.

The accepted exceptional-pair bound `Fusion196.Incoming.exceptional_next_four` implies that a palindrome produced by overflow forces the next two successive digit sums to double. The orbit continues through a hit. Every ordinary doubling directly gives a palindrome, so the extra exceptional-ratio test can be removed from the **all-time** criterion. `conjecture_iff_arithmetic_records` therefore retains only tests 1 and 2 below. This does not exclude overflow as the first hit. Looking only at a finite prefix without a further transition would lose the exceptional case on its last step.

If an exceptional hit occurs at t+1 before the next strict record u, `exceptional_record_delay` forces u ≥ t+3 and identifies equality exactly by 16S(t) > 11B. Here t < u and B is the record before u.

## Exact boundary and first-hit semantics

`P196/MassRecords/FirstClock.lean.txt` proves six public theorems. Its `prefix_iff` handles every finite N, including zero. Absence of a hit through N is equivalent to the scalar gap at sources 100 ≤ t < N and one possible exceptional-ratio defect test at N−1. `prefix_lookahead` shows that checking the same scalar inequality through source N suffices. `window_arithmetic_iff` removes even the last defect test for a **single** complete strict-record window since the exceptional step cannot be its closing edge and the forced doubling is inside the same window.

Suppose t is the first source of a digit-sum doubling. `locate_first` proves that the first palindrome occurs at t if the last exceptional-ratio boundary test fails, and at t+1 exactly if that test passes. `massFirst_iff` characterizes a first palindrome at time t+1 by the arithmetic prefix, previous boundary and the exact current doubling or exceptional pattern with two forced later doublings. Its input d,L is the actual canonical row at t.

`transport_frontier` consumes an existing first-hit iff with the quantifier order and conjunctions of [FullProfiledFrontier](https://github.com/taco-jpg/p196-algorithm/blob/24312e308a8bac32b6d3105f1531c98e688690c3/research/checkpoints/serotine11-first-hit/P196/Direct196Nongrowth/FullProfiledFrontier.lean.txt). It replaces both the no-earlier-hit and terminal palindrome hypotheses by `MassFirst`, preserving the supplied predicate F on the identical t,L,d and preserving its original cutoff b. The imported audit instantiates b=110 with F and the provider as explicit parameters. The historic binary dependency closure is unavailable in this checkout, so no direct native application of the historic 110 provider is claimed. The unconditional all-time and finite-window results above do not depend on that application.

## Exact binary locator for the first hit

`P196/MassRecords/BinaryClock.lean.txt` imports [BinaryFrontier](https://github.com/taco-jpg/p196-algorithm/tree/1b1ab0a81b18da773300dfebfc8fc62e134833f5/research/checkpoints/direct196-overflow-binary-code) and FirstClock. It proves an unconditional alternative to the historical provider adapter. No application of that adapter is required.

Theorem `original_first_frontier` says the original conjecture fails iff there is a time s ≥ 98 with the literal canonical p,W, the original bounds s+11 ≤ 4W and 2W ≤ s+7, the scalar inequality at all sources 100 ≤ t < s+2, and one of these disjoint alternatives.

* The row at s passes the earlier binary code test `Matches`. Then the first palindrome is at s+2 and the doubling at s+2 is automatic.
* The same row fails that test and S(s+3) = 2S(s+2). Then the first palindrome is at s+3.

`earliest_iff_alternatives`, `earliest_unique` and `binary_locator` certify that s+2 is the unique earliest source of a digit-sum doubling, with the two precise output clocks above. More generally `prefix_iff_no_code` proves that no palindrome through s+2 is equivalent to the scalar prefix through source s+1, restricted to t ≥ 100, and failure of the binary test at s. These are exact logical equivalences. Existence of the displayed witness is open.

## The exceptional clock after a hit

`P196/MassRecords/PostHit.lean.txt` now supplies `actual196_posthit`. For an actual source at t whose head pair is 11 and whose pair sums all belong to {0,11}, the next three iterates are palindromes. The fourth is a palindrome exactly when no two consecutive physical pair sums are both 11. In that case the fifth fails. This result concerns the hypothetical continued orbit and supplies no such source.

The earlier draft in `logs/PostHit-00` is superseded by `logs/PostHit-01`. All three stages passed on the latter, including the official replay and imported audit, with only propext, Classical.choice and Quot.sound. This module also uses the unchanged main `lean/P196/PalindromeRuns/Basic.lean`, Git blob 6fd3b47791aa325ae10df81175ac9751a49cd43e. The import-only build of that dependency is recorded in `logs/DependencyBasic-01`. No independent new proof credit is claimed for Basic.

## Exact test at one ordinary step

In `P196/MassRecords/Ratio.lean.txt`, `palindrome_iff_mass_clear` takes any canonical positive n, width L and actual digit row d. Let S be its digit sum, T the digit sum after one reverse-and-add, and q the full row of mirrored sums. A palindrome is reached in that step exactly if either

* T = 2S, or
* 11T = 4S and there is no coefficient 10 and no adjacent pair (a,9) with a ≥ 11, scanned from column zero upward.

The two local tests only apply in the exceptional ratio. A nine elsewhere is allowed by the scan itself. The existing Foundation theorem `exceptional_ratio_not_sufficient` gives 119 as a warning against ignoring the scan.

The new `clear_carry_lower` proves qᵢ ≥ 11cᵢ₊₁ under the scan. A propagating carry would have to start with a high coefficient and encounter a first nine. The exceptional ratio forces equality of the sums by the accepted carry balance, so every column must attain the lower bound. `exceptional_iff_mask` recovers the entire original zero/eleven mask with head eleven. `doubling_iff_low` recovers every coefficient ≤ 9 from zero total carries. The final iff applies the original `DecimalDigits.step_palindrome_iff` to these equivalences.

## The actual orbit in finite windows

In `P196/MassRecords/Windows.lean.txt`, `conjecture_iff_record_tests` proves an exact iff for the original `Lychrel196.Decimal196Conjecture`. Its right side contains no palindrome premise and is an unbounded family of finite tests. Write S(t) for the digit sum at time t. A window begins at a strict record r of value B and ends at the next strict record u. The original quantitative escape theorem bounds u by `escapeBound (decimalLength 196) B`. The earlier finite 100 theorem discharges outputs through 100. This independent Foundation-only route does not need the larger finite-110 dependency cone.

Every source belongs to a unique half-open window [r,u). `window_cover`, `window_unique` and `window_next_record` prove this with the literal orbit and actual strict maxima. The three remaining obligations in `Tests` are

1. At the closing step with u−1 ≥ 100, prove S(u)+9 ≤ 2S(u−1). The exceptional ratio is impossible on a strict increase.
2. For interior steps t ≥ 100, prove S(t+1)+9 ≤ 2S(t) only if 2S(t) ≤ B. Above this threshold doubling would set a new record.
3. For interior steps t ≥ 100 with 11S(t+1) = 4S(t), exhibit a coefficient 10 or an adjacent (a,9), a ≥ 11, in every canonical presentation of the actual source.

The theorem `jump_forces_hit` gives a direct disproof route. Any consecutive record jump with S(u)+9 > 2B forces a palindrome at that very u, even without first-hit assumptions. No such jump is exhibited. No one of the three all-window bounds is asserted here. Arithmetic uses only the first two, globally.

## Verification and recovery

The first two modules use only `P196.Foundations.LychrelDigitSums`, unchanged source SHA256 ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57, accepted object a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4. It was imported read-only. The original object Git blob is 63f80c5d3211e3835241337b7622593246519fb3. No prior proof was replayed. Each new module uses Lean 4.19.0, one thread, strict warnings, a 4 GiB address-space cap and 240 CPU seconds per stage. The imported audit checks exact applications and prints the endpoint axioms. Standard axiom union is propext, Classical.choice and Quot.sound. No custom axioms.

* Ratio passed all stages in `logs/Ratio-03`. The first attempt had a provider search-path failure. The second used two syntactic forms for the carry index in the base case of the induction. Both failures and their source snapshots are retained.

* Windows passed all stages in `logs/Windows-01`. The imported Ratio object was reused unchanged. Its source and object hashes are in the preceding receipt. The global theorem and jump criterion use propext, Classical.choice and Quot.sound.

* Arithmetic passed all stages in `logs/Arithmetic-02` after the retained field-notation failure in 01. It adds the unchanged [LowSafety provider at 2ad0ace6](https://github.com/taco-jpg/p196-algorithm/tree/2ad0ace66bc236a9481a8fe637a59337a1771cf8/research/checkpoints/incoming-alias-196), source 1ffce7048c35be67a2fce4bb7e70b3f1f87042accc0bf77b0d23f7d811612952, object fbc687fdef9f85406f59805f71f8d81295aecd6abbc41ed396b91f2dbcf1e9d9, with its original TerminalSaturation.Least closure. Use that checkpoint's object and dependency receipts before importing Arithmetic. The accepted Ratio and Windows objects were unchanged. Six additional theorems use the standard axiom union. The local two-doubling theorem uses only propext and Quot.sound.

* FirstClock passed all stages in `logs/FirstClock-02`. Attempt 01 retained an unfolded-definition mismatch and two syntactically different clock expressions in arithmetic automation. The final proof uses the same mathematical statements. Each theorem uses only propext, Classical.choice and Quot.sound.

* BinaryClock passed all stages in `logs/BinaryClock-02`. `logs/BinaryClock-01` contains the earlier 260-second timeout under shared host load. The successful retry used the same source under the shared serial lock, `gateQueued.py` and `providers.json`, which binds 34 read-only inputs by SHA256. Only the wall-time timeout changed to 900 seconds, with the same CPU limit. The BinaryFrontier dependencies are BinaryOrbit and BinaryCode in PR521 plus CanonicalGap, StrideCounts and CarryPartition in PR511. No dependency replay was run. The seven theorems have the standard axiom union.

Run from a scratch directory with the accepted Foundation object in `P196/Foundations`, the pinned compiler and official lean4checker on PATH and LEAN_PATH set to the scratch directory. Restore the .lean.txt files as .lean with the same relative paths. For each module NAME in order, the commands are

```sh
lean -D Elab.async=false -D warningAsError=true -j1 -o P196/MassRecords/NAME.olean P196/MassRecords/NAME.lean
lean4checker P196.MassRecords.NAME
lean -D Elab.async=false -D warningAsError=true -j1 NAMEAudit.lean
```

Exact original paths, command arguments, log bytes, timings, exits and hashes are in the stage subdirectories. `gate.py` records the original execution environment. To reuse accepted providers, decompress the corresponding object under `objects` and verify its SHA256 in the stage receipt before importing. No canonical full-build or merge is claimed.
