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

