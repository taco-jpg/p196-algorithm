# Unbounded-width U18 controls with eight actual ancestors

## Checked statement

Let F_n be the original folded word with pairs [1,4,12,14] followed by n+7
copies of15, and no center. Let U_n have pairs [11,7,18,12,4] followed by
n+7 copies of6, and no center.

For every natural n, a positive ordinary decimal integer z represents F_n.
All fifteen specified folded rows represent the SAME reverse-and-add orbit of z.
At time8 that orbit represents U_n, and its first palindrome is at time15.
The source width is22+2n and the U width is24+2n, hence widths are unbounded.
Every canonical integer realization of F_n has this first-palindrome property.
Every original DFA satisfying Closed and Safe rejects F_n, for any state count.

Namespace: P196.Direct196Nongrowth.U18WidthFamily599.

- family_shape and u18_shape give the exact words.
- stage_step supplies fourteen original physical Step transitions for arbitrary n.
- all_stages transports one supplied numeric orbit through times0..14.
- first_palindrome_fifteen excludes every earlier time and proves a hit at15.
- unbounded_width_controls supplies positive realizations and the actual ancestors.
- every_closed_safe_DFA_rejects uses the unchanged repository definitions.

The finite data are checked by fourteen kernel-decidable legal witnesses.
The arbitrary-parameter argument reuses Arithmetic622.legal_original_step,
NumericSemantics.step_represents and step_source_realizable. These accepted
suppliers were not rebuilt or replayed.

## Scope

No entry from196, arbitrary-depth ancestry, or all-N DFA impossibility is asserted.
The modulo99 and artificial-clock width alignments of the separate finite control
are not inherited here. The positive integer is existential; this packet does not
identify it with the proposed decimal1499 ++8^(2r+7)++7^(2r+7)++5300.
The rejected language is F_n, not every word beginning11,7,18.
The decimal196 conjecture remains unresolved.

## Verification and preserved history

Lean4.19.0 compiler92c3d35b and official lean4checker4265f596 were used.
Each new module passed strict compilation, unchanged-object replay and a fresh
full imported type/axiom audit. The14 certificate endpoints are axiom-free;
the11 consumers use only subsets of propext, Classical.choice and Quot.sound.
All37 accepted dependency source/object hashes match the published622 closure.
Independent639 and630 specification reviews ran no native commands.

Data invocation01 lost its executor before a terminal outcome was recovered.
Original source, started record and output remain INTERRUPTED_UNKNOWN.
Last observed elapsed wall time:93.12625932693481seconds; CPU cost is unknown.
Invocation02 changed decide +kernel to standard decide with all14 statements
and literal witnesses unchanged, then passed all three gates.

Consumer invocation05 failed only on the name of an existing Std lemma.
Invocation06 uses List.replicate_append_replicate; statements and audit unchanged.
Audit08 failed writing its started record due to ENOSPC, before Lean launched.
After hash-checked duplicate-provider deduplication, audit09 alone was retried.
The first local audit-summary parser assumed single-line axiom lists; the parser
was corrected without repeating the actual native audit.

RESULT.json and AXIOM_REPORTS.json bind actual sources, objects and completed
stage receipts. All available failed/interrupted sources and logs are retained.

## Reproduction

Restore the exact dependency pairs listed in PROVIDER_INTAKE.json using the
accepted source closure at commit f6395e679cff69452000884e67f39e7d4f4a3796.
Copy archived .lean.in files to their displayed .lean names in an isolated root,
then use that root as LEAN_PATH. Compile U18WidthData, replay its emitted object,
run U18WidthDataAudit, then do the same for U18WidthProof. Actual command vectors
are in logs/*.json. The .olean.gz files preserve the original accepted objects.

The generator is an untrusted constructor of the finite certificate data,
not a proof oracle. Lean establishes the mathematical claims.
