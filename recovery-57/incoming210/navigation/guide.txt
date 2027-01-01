# Repunit quotient dynamics and obstruction reports

**Source interval:** after `ce08eb9466dc1d27410cab103b4538002ee421b9` through `ffc5798da67bd2817754cb6ee337d1e626c861bc`.

This guide connects six exact paper reports and one deterministic regression script from that source cut. Start with the construction or obstruction relevant to a proposed orbit; use [OPEN_PROBLEMS](../../../docs/OPEN_PROBLEMS.md) for the authoritative remaining obligations. Existing reports elsewhere in this directory retain their separate source and verification scopes.

## Reading routes

| Report | Purpose | Status boundary |
| --- | --- | --- |
| [Residue-99 signed two-stock quotient](residue99-signed-two-stock-quotient.md) | Actual-width quotient/borrow formulas, two descending nonpalindromic clocks, and fixed-borrow perturbation rigidity. | No stock replenishment, inductive renewal or finite Lychrel seed. |
| [Odd-tail GF rigidity and head obstruction](../../obstructions/periodic-bulk/odd-tail-gf-rigidity-and-head-obstruction.md) | Strict growth/no-growth head obstruction and guarded period-five odd bulk. | Under strict GF, the third folded pair cannot remain odd at both phases forever. Exceptional collars and center matching remain outside the guarded bulk argument. |
| [Variable-clock homogeneous odd-tail obstruction](../../obstructions/periodic-bulk/variable-clock-homogeneous-odd-tail-frobenius.md) | Extends the companion obstruction to nonzero homogeneous finite-support evolution with infinitely many growth clocks and no four consecutive growth clocks. | Requires exact oddness and ordinary-interior carries. Cap injection, truncation and nonhomogeneous recurrences are not excluded. |
| [Ancestry-compatible inverse-fiber normalization](ancestry-compatible-inverse-fiber-normalization.md) | A counterexample to extremal ancestry selection and carry-conditioned uniqueness of the middle state in a fixed target/width/borrow fiber. | A compatible one-step predecessor does not establish an unbounded recursively closed safe family. |
| [Periodic-seam resource rigidity](periodic-seam-resource-rigidity.md) | Directed physical seam locality and restrictions on affine parameter changes under bounded macro width gain and observable spanning seams on the stated lattice cone. | Locality does not prove seam persistence or safety. Variable width gain, evolving periods and unbounded collars retain their stated scope. |
| [Postcontact alternating-carry regeneration](postcontact-alternating-carry-regeneration.md) | A genuine two-clock regeneration gate, safety through the next actual contact, and an exact carry loss/recovery ledger. | No deterministic bridge from that contact to the next gate is proved; unbounded gate sizes do not give one all-time orbit. |

The two odd-tail reports are companions in `reports/obstructions/periodic-bulk/`; their original relative cross-link is preserved. For renewal questions, read the postcontact report together with the residue-99 and seam reports. For inverse construction, read the ancestry report before choosing extremal representatives.

## Reproduction

The companion [integer regression script](../../../calculation/dynamics/repunit-renewal/check_postcontact_alternating_carry_regeneration.py) uses the Python standard library. From the repository root, its canonical command is:

```sh
python3 calculation/dynamics/repunit-renewal/check_postcontact_alternating_carry_regeneration.py
```

The script covers sampled gate families, safety to first contact, early-switch cases, bounded short-head cases and physical carry identities. It is separate from the paper proof. Original reported counts are historical claims; this guide records no new execution. The odd-tail and seam reports also retain their embedded finite checks and their original limitations.

## Verification scope

All six reports explicitly decline Lean kernel verification. Preserve each statement's actual-width, carry, oddness, calendar, collar and domain hypotheses. A paper implication, finite check, counterexample to a proposed method or scoped obstruction supplies no current Lean/native acceptance for a migrated claim. Exact formalization and current verification remain pending where required.

Neither these reports nor this script establishes a decimal Lychrel seed or settles P196. [OPEN_PROBLEMS](../../../docs/OPEN_PROBLEMS.md) is the sole mathematical backlog; [FORMALIZATION_BACKLOG](../../../docs/FORMALIZATION_BACKLOG.md) is generated coverage.
