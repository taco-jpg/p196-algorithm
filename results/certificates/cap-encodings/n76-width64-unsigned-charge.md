# Bounded charge quotient for compact width64 encoding

LEAN-VERIFIED. Canonical registry: [N76ChargeBinaryEncoding.json](../../../lean/registry.d/boundaries/seam76/charge-binary-encoding/N76ChargeBinaryEncoding.json); source: [Basic.lean](../../../lean/P196/Boundaries/Seam76/ChargeBinaryEncoding/Basic.lean).

`N76LiteralBridge.AlternatingCharge.width64_unsigned_affine` proves, for every original First228 stream of width64 and every phase below228, the existence of `z : Fin 256` with

`alternatingSum (Q t) + 1408 = residue t 64 + 11 * z.val`.

The constant is `11*128`. Original coefficient bounds imply an absolute alternating-sum bound of1152, so the canonical integer quotient shifted by128 fits in8 unsigned bits. The proof imports the complete arbitrary-width charge theorem and preserves every original accepted stream.

This endpoint supports a smaller arithmetic CNF after the selector-table model exhausted resources. It adds no stronger mathematical restriction than the preceding full-charge theorem and claims no accepted return, no exclusion, and no decision of P196. Historical task provenance names `binary_encoding_proof_manifest.json`; that file is not part of this repository snapshot. Current inspectable evidence is the [canonical registry](../../../lean/registry.d/boundaries/seam76/charge-binary-encoding/N76ChargeBinaryEncoding.json), [exact Lean source](../../../lean/P196/Boundaries/Seam76/ChargeBinaryEncoding/Basic.lean) and [source-bound integration receipt](../../../reports/verification/integration/uniform-caps/merged773/source_binding.json), with the [original verification report](../../../reports/verification/integration/uniform-caps/merged773/verification.json).

The filename above identifies the original standalone proof manifest; that historical checkpoint file is not included in this checkout. The current canonical source bytes are instead bound by the retained [merged integration receipt](../../../reports/verification/integration/uniform-caps/merged773/verification.json), [source binding](../../../reports/verification/integration/uniform-caps/merged773/source_binding.json), and [integration guide](../../../reports/verification/integration/uniform-cap-contributions.md). The original manifest reference is preserved as historical provenance, not presented as an available local file.
