# Incoming images on the decimal 196 orbit

These are inactive Lean 4.19.0 checkpoints for [PR 534](https://github.com/taco-jpg/p196-algorithm/pull/534). The namespace is `Fusion196.Incoming`. No all-time certificate has been instantiated.

## Checked statements

* [IncomingAlias](IncomingAlias.lean.in) proves that at literal times 13 and 19 an actual successor and a palindromic successor of another input share their folded word. The targets are forced from the literal seed on every deterministic transition table. Excluding all images of forbidden sources would therefore remove mandatory states. The separate collision 9002 and 9902 keeps the growth choice equal. In this example the shared target itself is bad.
* [LowSafety](LowSafety.lean.in) reduces safety of a closed language to rejecting sources with every mirrored sum at most nine. Exceptional inputs with head 11 and coefficients in {0,11} have all successor coefficients at most four. Closure supplies the additional row. The proof also handles the unchanged mask completion problem.
* [BadImageTest](BadImageTest.lean.in) gives the target-only criterion for an admissible surviving image to have some forbidden parent. Each pair sum is even and the optional doubled center is a multiple of four. The forbidden folded parent is uniquely the halved word. Several ordinary integers may realize it.
* [ExactSurviving](ExactSurviving.lean.in) gives the **actual selected parent** test. For any admissible source whose successor is itself outside `BadWord`, `source_bad_iff` identifies a palindrome-producing source exactly when the edge preserves width and the target passes `splitB`. The parity test removes every nine mark. The [original complete recovery theorem](https://github.com/taco-jpg/p196-algorithm/tree/edf9b55d5405e7cf7af609579167fe8d2cad3f91/research/checkpoints/nongrowing-nine-code) then fixes all same-width parent coefficients. It is essential to include the successor condition when testing both exceptional and low sources with this equivalence.

## Reproduction

Use the exact initial imports from main `24312e308a8bac32b6d3105f1531c98e688690c3` and the pinned NineCode object listed in [provenance.json](provenance.json). The original sources and objects are identified by SHA-256. The checkpoint changed no active module. Copy each top-level `.lean.in` to a separate build directory, removing only the final `.in`. Put this directory and both import roots in `LEAN_PATH`. Run the following with the Lean 4.19.0 release and the official lean4checker at `e11f65c651edd58d68ba260015d2bfde5102cd7f`.

```sh
set -e
for M in IncomingAlias LowSafety BadImageTest ExactSurviving
do
  lean -j1 -DwarningAsError=true -o "$M.olean" "$M.lean"
  lean4checker "$M"
  lean -j1 -DwarningAsError=true "Audit$M.lean"
done
```

Each `*.verified.log` records the imported endpoint types and axiom lists. All 34 endpoints use only subsets of propext, Classical.choice and Quot.sound. For read-only downstream use, the same checked objects are packaged as base64 of xz data. Match the decoded bytes against the object hashes before import. Superseded source attempts are isolated under `attempts/`. Attempt 03 for ExactSurviving stopped during the shared queue with no exit status and no output object. Attempt 04 used identical source bytes and passed.

The isolated check of repository metadata initially flagged active file extensions, now replaced by inactive snapshots. Historical checkpoint auditing was incomplete in the shallow checkout. Whole-repository verification and integration remain separate.
