> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/reports/research/AAECLowPairProjection/README.md). The [preserved original](README.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Complete low-frame pair projection

**Accepted standalone Lean 4.19 proof.** Source SHA256 `585302719cec486b755d5be463dff645adfdda10c704d8326d469ca1291b72eb` compiled with strict warnings; the official checker replayed the same object successfully. This receipt is separate from canonical repository integration.

For the two actual source coefficients \(a,q\), the actual target coefficient belongs to
\[
\left\{\bigl(q+\lfloor(a+\ell)/10\rfloor\bigr)\bmod10
       +(q+h)\bmod10:\ell,h\in\{0,1\}\right\}.
\]
The two carries are the bounded exits of the actual prefix and reverse suffix. The proof reuses `accepted_aligned_pair`, `exit_bound`, and the existing non-nine carry-reset theorem. It does not repeat the earlier high-frame projection.

The original `Right228` consumer retains all 228 physical edges, the actual closing edge, arbitrary scalar rotation, both normalizers, and possibly variable widths. It requires \(j+2\le |R_t|\) at every phase. Source columns are \(j,j+1\); the target is \(j\) for a moving frame and \(j+1\) otherwise.

The finite table contains **741 entries**. Its membership theorem is exactly the bounded support relation. These are necessary local constraints; no claim of complete-cap realizability is made.

## Actual verification

- Strict compiler: exit 0, 672.567 seconds.
- Official same-object kernel replay: exit 0, 3.735 seconds.
- 100 accepted dependency source/object pairs reused; zero dependency rebuilds.
- Four audited endpoints. Table size is axiom-free; the other three use only `propext` and `Quot.sound`.
- Accepted object SHA256: `4760e00c88727647b63f5242be718df5d015796d986f77e26c69760f8e2d2d05`.

The original source, runner, report, logs, failed attempts, and recovery locators are retained here. Earlier attempts ended with a native interruption, an unsolved propositional goal, and a wall timeout. None was accepted. The later unaccepted Core/Table decomposition was superseded when this complete module passed.

The exact accepted object and receipts are retained in Library file `libfile_ad3891d9fca88191ba295aab07a18c1d`, version 0, archive SHA256 `99472c352f8129011433d6d3b374de5eb84cb0a1c4b497fa131dab0b03c27c97`.

This result is being applied to the existing CSP frontier. It supplies no cap pair, First228 witness, decimal Lychrel witness, or proof about 196. **P196 remains unresolved.**

## Canonical intake snapshot

The report source snapshots use the `.lean.txt` archival suffix. Their bytes and immutable original paths are recorded in `../UniformCapPairConstraints/integration_source_manifest.json`; failed variants remain unaccepted. The byte-identical accepted active sources are proposed under `lean/P196/UniformCapGluing/` in the separate four-module intake. Its canonical changed-closure gate and main publication remain pending; the actual standalone acceptance above is unchanged.
