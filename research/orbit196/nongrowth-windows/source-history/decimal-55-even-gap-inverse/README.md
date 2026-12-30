> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `126967e788dd32598dbf63c6974dee38640b2a04` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/126967e788dd32598dbf63c6974dee38640b2a04/research/checkpoints/decimal-fam5-inverse/README.md).

# Decimal 55 with an even zero gap

This research checkpoint concerns the sole remaining digit of the nine families in Agent119's EightFamilies.lean. Main base `24312e308a8bac32b6d3105f1531c98e688690c3`. Source snapshots have the suffix `.lean.txt` to stay outside the active module registry. The reproduction script restores the unchanged Lean bytes in a temporary work directory. Original compiled-source commit `675575cde38c3dec45e02e803d78c13ee9831530` retains the original `.lean` filenames.

## Necessary conditions for the literal orbit of 196

If `orbit 196 t = 55 * (10^(2*r+2)+1)`, then five steps earlier the three outer sums of mirrored decimal digits are **5, 7, 4**, in that order, and the center sum is present and belongs to **2, 6, 12, 16**. This holds at arbitrary natural t and r, without assuming a first hit or a particular carry history. See `DecimalFam5.orbit_five` in [FamOrbit.lean](FamOrbit.lean.txt). A center sum is twice the middle digit.

The stronger `orbit_inverse` places the three entire earlier folded words at t−3, t−4 and t−5 in the explicit six-, six- and eighteen-state machines in [FamTables.lean](FamTables.lean.txt). Each machine reads outside to inside and checks its exact optional center. State 1 starts a scan and zero denotes a missing edge. Necessary membership does not imply actual reachability from 196.

The proof reuses Agent119's `early_or_short`, `last_step_overflow`, `last_step_no_overflow`, `middle_overflow` and Agent103's `middle_no_overflow_five` to reach the half-word 2, 12 followed by r nines and no center. [FamInverse.lean](FamInverse.lean.txt) proves a finite certificate rule for transporting whole-word acceptance backwards through Agent107's actual folded transducer. A row marked zero on the input side represents a partial path that cannot reach an accepting center. The proof retains both initial carries, every valid reflected bit and every possible terminal, including a shifted extra pair. The three literal certificate checks use kernel reduction. The Python experiment `python3 explore.py 5` suggests candidate languages. Its general implementation and any deeper experimental output are not certified.

## Evidence

The original three successful compiles were FamInverse attempt 2, FamTables attempt 1, and FamOrbit attempt 4. Earlier failed source and diagnostic snapshots in the [evidence archive](evidence/first/attempts.tar.xz) are excluded from the build. Warnings mentioning placeholders in failed elaborations are not proof evidence. [Verification](evidence/first/verification.log) records the identical object hashes, official lean4checker replay and fresh [axiom audit](FamAudit.lean.txt). The replayed new objects are preserved in [objects.tar.xz](evidence/first/objects.tar.xz). Foundation and three Agent107 objects were reused from matching main source builds. The remaining main dependency objects were rebuilt only to import these lemmas. [Dependencies](evidence/first/dependencies.sha256) records both source and object hashes.

To reproduce in a fresh checkout with Lean 4.19.0 and official lean4checker `e11f65c651edd58d68ba260015d2bfde5102cd7f` in PATH run `bash research/checkpoints/decimal-fam5-inverse/reproduce.sh` from the repository root. This is scoped verification. No repository-wide acceptance or solution to the decimal 196 problem is claimed.

## Four-step spacing and carry counts

[DecimalFam5.orbit_spacing](FamSpacing.lean.txt) proves the half-word begins with 10. Reading inward past this boundary and including the center, the non-nine entries alternate 14, 4, 14, … . The center is a marker, and between successive markers at least one 9 is compulsory. The first marker occurs immediately after 10. The inductive predicate `Spaced` records the phase even at the center.

The balance `2 * xs.sum + c.getD 0 = 18 * xs.length + a` follows by induction on the remaining tail xs and expected marker a. The orbit statement [DecimalFam5.orbit_four_counts](FamCounts.lean.txt) gives width **2r+3** and decimal digit sum **9r+17** four steps before a hit. In the next addition exactly **r+3 outgoing carries** occur, including the final carry. This explicitly reuses the published `P196.ResidualFivePredecessorDigitMass.predecessor_digitSum` result for the following digit sum **9r+7**, after proving that its exact fiber hypothesis holds.

[Second verification](evidence/second/verification.log) covers both new proof objects and [four imported endpoints](FamAuditCounts.lean.txt). The original accepted attempts are FamSpacing 2 and FamCounts 3. Failed sources, diagnostics, dependency build commands and the additional source and object hashes accompany the verification. The full-repository scripts are separate from this proof check. The initial checkout audit reported 43 missing or mismatched records elsewhere. The original unregistered-source catalog discrepancy led to the .lean.txt packaging. The retry of the catalog writer exited 137 under shared machine pressure and the follow-up was interrupted. No generated catalog change or full integration is included.

## Positive even gaps and six preceding carry sums

The alternating digit sum O starts with a plus sign at the units digit. [DecimalFam5.orbit_gap_filter](FamOdd.lean.txt) gives **O ≡ 33 modulo 55** at time t−4 for every canonical representation of that row. In particular O ≤ −22 or O ≥ 33. Write xs for the half-word after removing the leading 10 and excluding the central marker. Count each marker followed by a positive even number of nines before the next marker. The last such run ends at the central marker. There must be **at least five** such runs, and **at least six** when O is positive.

[Spaced.deviation_eq](FamGap.lean.txt) gives the exact signed deviation from the all-nine row. The empty tail has phase 1, a nine negates it, and a marker adds two. The resulting equality is `2 * O = 11 - 5 * phase xs`. The spacing theorem ensures that the first marker is in place. [Spaced.gap_bound](FamGap.lean.txt) then bounds the distance from phase 1 by twice the number of even runs. Divisibility of the actual row by 11 rules out every phase strictly between −11 and 11.

[DecimalFam5.prior_six](FamOdd.lean.txt) transfers the same signed residue and disjunction to `Canonical121.oddCell W K 6`, using the actual six width parities and signed carry sums from t−10 through t−5. Existence of this window follows from the provider's `actual196_window`. The proof reuses the main theorem excluding palindromes through time 100, so this adds no hypothesis on t.

The signed arithmetic imports [Alternating121 and CarryMemory](https://github.com/taco-jpg/p196-algorithm/tree/bb4bb170ed3594390646eb7fd36839dc8b67f94e/research/checkpoints/canonical-alternating-121) from PR #527. See the exact [provider checksums](evidence/third/provider.json) and pinned source fetch in [reproduce.sh](reproduce.sh). The signed branch imports FamSpacing and uses a separate object directory for the matched provider dependencies. The earlier count branch is unchanged.

[Third verification](evidence/third/verification.log) covers FamGap attempt 2, FamOdd attempt 1 and [the imported endpoints](FamAuditGap.lean.txt). The [attempt archive](evidence/third/attempts.tar.xz) preserves the failed first elaboration and both successes. The first FamOdd replay was [interrupted](evidence/third/interrupted.log) before a verdict. The unchanged object then passed replay. The [provisional status](evidence/third/PROVISIONAL.md) describes the earlier snapshot at [9e2c2999](https://github.com/taco-jpg/p196-algorithm/commit/9e2c29997373f45fa3bdfe90d394ce166f016a5d). These conditions leave the residual family open.

## The ordinary integer two steps before a hit

[DecimalFam5.orbit_residue](FamResidue.lean.txt) proves the following implication at every time and every parameter r.

```
orbit 196 t = 55 * (10^(2*r+2)+1)  →  orbit 196 (t-2) % 121 = 33
```

For an actual hit let O₄ and O₃ denote the alternating digit sums at t−4 and t−3. Let K₄ be the alternating sum of all outgoing carries in the addition at t−4, including the top carry. In each case the units sign is positive. [orbit_coupling](FamResidue.lean.txt) gives **O₄ = 5 K₄ − 2**, **O₄ + 5 O₃ = −22** and **K₄ ≡ 7 modulo 11**.

[Spaced.signed_segment](FamStrip.lean.txt) strips one reflected pair at a time. The inner segment with first expected marker 14 has final carry one. Its signed sum B satisfies `2 B = 1 + phase xs`. The two outer tens give `2 K₄ = 3 − phase xs`. The signed deviation identity from the previous checkpoint then fixes O₄. Applying the two parity branches of [Canonical121.step121](https://github.com/taco-jpg/p196-algorithm/blob/bb4bb170ed3594390646eb7fd36839dc8b67f94e/research/checkpoints/canonical-alternating-121/Alternating121.lean.in) gives the numerical residue. All digit witnesses are canonical for the original decimal orbit.

[Fourth verification](evidence/fourth/verification.log) records both kernel replays and [eight imported endpoints](FamAuditResidue.lean.txt). The accepted sources are FamStrip attempt 2 and FamResidue attempt 3. The [attempt archive](evidence/fourth/attempts.tar.xz) preserves all diagnostics and source variants. [Object archive](evidence/fourth/objects.tar.xz) and [hashes](evidence/fourth/verified.sha256) cover the two newly checked modules. The general decimal question and exclusion of this family both remain open.

## Every common column carries exactly once

[orbit_complement](FamComplement.lean.txt) identifies the two carry sequences themselves. The width at t−3 is one greater than the width at t−4. For each shared physical column i exactly one of the additions at t−4 and t−3 sends an outgoing carry. The final, additional column at t−3 sends none. Thus the carry totals alone lose information.

The argument uses [all_neighbors](FamAdjacent.lean.txt), including the neighbors on both sides of the center. If q is the fourth ancestor's full mirrored-sum row of length L and i+1 < L, then

```
9 ≤ q(i+1) + output(q,L−1−i) ≤ 18.
```

[complement](FamComplement.lean.txt) propagates the complementary carry condition across one more column. It also fixes the next output digit plus nine as precisely the middle expression above. This is a pointwise equality with physical decimal indices.

Write K₃ for the signed carry sum at t−3 and O₂ for the alternating digit sum at t−2. [orbit_signed_pair and orbit_last_sums](FamPartner.lean.txt) give **K₄+K₃ = 1**, **O₃ = K₃−5**, **O₂+11O₃ = −55**, **O₂ ≡ 66 modulo 121**. In particular O₂ ≤ −55 or O₂ ≥ 66. The numerical residue of the row itself remains 33 modulo 121. Neither test assumes a first hit or a particular size of r.

[Fifth verification](evidence/fifth/verification.log) includes three successful kernel replays and [thirteen imported endpoints](FamAuditPartner.lean.txt). The accepted sources are FamAdjacent attempt 1, FamComplement attempt 3, and FamPartner attempt 2. [Attempts](evidence/fifth/attempts.tar.xz) · [objects](evidence/fifth/objects.tar.xz) · [hashes](evidence/fifth/verified.sha256). These results are conditional restrictions on an orbit hit of the stated family.

## Exactly one extendible predecessor

This part concerns ordinary positive integers, including numbers outside the 196 orbit. A target y has a canonical digit function d and width M. Its folded column sums must equal `⟨2 :: 12 :: List.replicate r 9, none⟩`, including the case r = 0. A parent of a positive integer y means a positive integer z with `step z = y`.

[DecimalFam5.target_unique_parent](FamUnique.lean.txt) proves that **if y has any parent, exactly one of its parents has a parent**. Consequently one-step and two-step survivors coincide on this whole target family. The unique extendible parent is the explicit integer `middle d M`. Many distinct parents may map to it.

[recover](FamRecover.lean.txt) starts at coefficient 10 and reads d from the second digit up, using only the preceding coefficient and the new digit. The value of the first M−1 recovered coefficients is the middle integer. Under the same one-step existence hypothesis, [target_sources_iff](FamUnique.lean.txt) proves a two-sided criterion. A canonical positive x with digits u and width L satisfies `step (step x) = y` exactly when M = L+1 and all L of its column sums agree with `recover d`. This describes every two-step source, including every canonical digit splitting of the recovered word. [orbit_recover](FamRecover.lean.txt) supplies the separate specialized result for the original orbit.

The uniqueness direction uses [pull_digits, m4_profile and target_recovery](FamSquare.lean.txt) to derive the neighbor assumptions from the target word. The existence direction [realize_third](FamLift.lean.txt) constructs a complete path of the original Agent107 transducer for every accepted third-ancestor word. Its final center supplies the last output letter. The lifted predecessor can differ from the original one-step witness. [folded_step_eq](FamUnique.lean.txt) proves they have the same next value by recovering the width and both reflected halves from the complete folded word.

[Sixth verification](evidence/sixth/verification.log) records four kernel replays and [eighteen imported endpoints](FamAuditUnique.lean.txt). The accepted attempts are FamRecover 1, FamSquare 1, FamLift 2 and FamUnique 1. [Attempt archive](evidence/sixth/attempts.tar.xz) includes the source hashes and build logs of the additional main transducer imports. [Objects](evidence/sixth/objects.tar.xz) · [checksums](evidence/sixth/verified.sha256) · [commands](reproduce.sh). No bound on the number of iterates of 196 was used to prove the generic equivalence.

## Three-step ancestors and the width-four exception

For the same ordinary target y with canonical digits d of width M, [three_iff](FamThree.lean.txt) proves

```
(∃ x, 0 < x ∧ step (step (step x)) = y) ↔ 4 < M ∧ HasParent y
```

The condition M > 4 excludes the empty-middle case. [three_source](FamThree.lean.txt) proves that every such source has width M−1 and M ≥ 8. It also proves that **every** three-step source has the same divisibility by eleven as the unique extendible parent `middle d M`. Thus [three_dvd11_iff](FamThree.lean.txt) adds exactly one further test, `11 ∣ middle d M`, to the right side when x must be divisible by eleven.

The new path [realize_fourth](FamExtra.lean.txt) uses no growth and starts with the three column sums 5, 7, 4. The successive emitted letters are 10, 14, 9. Thereafter a digit 9 is copied, a 4 is produced by 12, and a 14 is produced by 6. The state carries are checked in both directions, including the two permitted terminal centers. The original Agent107 numeric realization theorem turns the path into a positive source. Necessity uses the full fifth-ancestor language.

[Seventh verification](evidence/seventh/verification.log) records two kernel replays and [eight imported endpoints](FamAuditThree.lean.txt). Both modules passed on the first attempt. [Attempts](evidence/seventh/attempts.tar.xz) · [objects](evidence/seventh/objects.tar.xz) · [checksums](evidence/seventh/verified.sha256). This is a statement about the full inverse fiber. It does not decide whether 196 reaches that fiber.
