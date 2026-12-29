# Decimal 196 and exact digit-sum transitions

Research checkpoint against main `24312e308a8bac32b6d3105f1531c98e688690c3`. These source copies are outside the active build. P196 remains open.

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

The theorem `jump_forces_hit` gives a direct disproof route. Any consecutive record jump with S(u)+9 > 2B forces a palindrome at that very u, even without first-hit assumptions. No such jump is exhibited. No one of the three all-window bounds is asserted here.

## Verification and recovery

The only external project dependency is `P196.Foundations.LychrelDigitSums`, unchanged source SHA256 ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57, accepted object a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4. It was imported read-only. The original object Git blob is 63f80c5d3211e3835241337b7622593246519fb3. No prior proof was replayed. Each new module uses Lean 4.19.0, one thread, strict warnings, a 4 GiB address-space cap and 240 CPU seconds per stage. The imported audit checks exact applications and prints the endpoint axioms. Standard axiom union is propext, Classical.choice and Quot.sound. No custom axioms.

* Ratio passed all stages in `logs/Ratio-03`. The first attempt had a provider search-path failure. The second used two syntactic forms for the carry index in the base case of the induction. Both failures and their source snapshots are retained.

* Windows passed all stages in `logs/Windows-01`. The imported Ratio object was reused unchanged. Its source and object hashes are in the preceding receipt. The global theorem and jump criterion use propext, Classical.choice and Quot.sound.

Run from a scratch directory with the accepted Foundation object in `P196/Foundations`, the pinned compiler and official lean4checker on PATH and LEAN_PATH set to the scratch directory. Restore the .lean.txt files as .lean with the same relative paths. For each module NAME in order, the commands are

```sh
lean -D Elab.async=false -D warningAsError=true -j1 -o P196/MassRecords/NAME.olean P196/MassRecords/NAME.lean
lean4checker P196.MassRecords.NAME
lean -D Elab.async=false -D warningAsError=true -j1 NAMEAudit.lean
```

Exact original paths, command arguments, log bytes, timings, exits and hashes are in the stage subdirectories. `gate.py` records the original execution environment. To reuse accepted providers, decompress the corresponding object under `objects` and verify its SHA256 in the stage receipt before importing. No canonical full-build or merge is claimed.
