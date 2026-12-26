# Independent review: residue-compatible 104189 control

Status: PASS_SOURCE_ONLY_NATIVE_PENDING. All 72 independent checks pass; no source correction is requested.

Selected source fdccde6b4608ded9e9ddb1a74d24e1dabd8c0109 (6,602 UTF-8 bytes) is unchanged. Author index641739fbea33b0afe642aa12e9257c8e07452e27. The sole endpoint residue_compatible_four_step_ten_four_eighteen_nine_control has zero caller inputs 和 all33 result fields.

## Independent arithmetic

| Row | Canonical numeral | Width | Mod99 | Mod11 | Mod3 | Next retained clock |
|---|---:|---:|---:|---:|---:|---|
| 0 | 100090007995549 | 15 | 22 | 0 | 1 | G |
| 1 | 1045689708085550 | 16 | 44 | 0 | 2 | NG |
| 2 | 1601497787950951 | 16 | 88 | 0 | 1 | NG |
| 3 | 3192095665892012 | 16 | 77 | 0 | 2 | NG |
| 4 | 5295081331794925 | 16 | 55 | 0 | 1 | No further retained edge |

The independent program uses repeated BigInt division for digits 和 arithmetic reversal, independently of the author's string-reversal construction. It checks79 digits,79 paired coefficients,84 carry boundaries, four numerical transitions, 和64 full nextColumns coefficients. Every canonical representation has the exact value, bounded digits, positive width 和 nonzero lead; full admissibility includes symmetry 和 the odd-centre parity condition.

The final complete paired row is [10,4,18,9,9,15,2,6,6,2,15,9,9,18,4,10]. The first four rows have coordinate-five values9,8,18,17 和 reflected cuts at width-minus-six0,1,1,1. Thus the supplied data retain the c5=8 branch on the SAME full numerical history.

The actual196 reference numerals at times4–8 are13783,52514,94039,187088,1067869. Their residues modulo99 are22,44,88,77,55. The statement compares canonical numeral residues; it does not identify these numerals with the much larger control values.

## Complete source 和 interface

Each of33 result fields has its own predicate in the saved mechanical record. Fields1–5 fix all numerals;6–8 establish canonical/admissible/decimal-width data;9–14 retain the seed orbit, numerical steps, all literal coefficients, actual widths, full physical joins 和 four clocks;15–20 retain widths 和 target104189;21–24 retain all congruences;25–29 retain older coefficients;30–33 retain the four reflected cuts.

The source's33-component constructor has29 ordinary decide terms plus the expected canonical, admissibility, decimal-width 和 full-join applications. The full join transfers Fin targetWidth evidence to every Nat index below the complete target width, including the added leading position of the first growing edge. The four clock claims range over Fin4; the final row is not assigned a nongrowing next edge.

The sole import is accepted Foundation8a865176625283648a8a20dd2411ed77670eb0a2. Both public Foundation contracts were read at their exact source identities. All three private finite helpers are byte-exact from10c43612104c212b8f13d577a6d68b7f6c7e110a after control→residue renaming. That donor is SOURCE_REVIEWED_NATIVE_PENDING_NOT_IMPORTED; it is not treated as an accepted dependency.

All six support definitions, the complete zero-argument result, 和 the full imported example match source/APIb8a737f67f5f357b5f6492495f3832dbfc2f9717/types409eff46123bd4fe69ac97593e2d5dd23126ffa3/audit4a16425957bef406aed3e7121bc90a366e2d03aa exactly. The imported example applies the whole endpoint. The sole source axiom print names it correctly.

Ordinary source has no proof hole, custom axiom, imported private lookup, metaprogramming command, or native evaluator. Options remain autoImplicit=false,Elab.async=false,maxRecDepth=100000,maxHeartbeats=2000000. This source inspection is not a Lean elaboration or resource-success claim.

## Inverses 和 reproduction

All four complete creation stages in492ea8e367e16818bdc736c0a9e40deb45871015 were applied forward 和 backward. They reproduce source/API/types/audit exactly 和 restore the empty Git blob, checking UTF-8 byte identities separately from UTF-16 edit coordinates. Author39 reproduces byte-exactly. The author's corrected helper-length threshold affected its verifier only; the Lean source is unchanged.

Executable: 7fa15267682a07af16a09ebc35803fff4f0a9e5f; entry point verifyResidueControl(parsedInput).
Complete literal input: d68fd349c2c518f44ed9130c8684c6b88d80d007.
Mechanical72: 86b861c42421b038c3f946c143b87da2dc6480a1.

## Scope qualification

This one specified finite history satisfies the stated local104189 configuration with the mod11/mod3 restrictions 和 matching mod99 phase. Those residue conditions alone therefore leave a concrete compatible history. No actual196 membership or nonmembership theorem, or proof/disproof of P196, is asserted.

Native compilation 和 acceptance remain pending. The frozen18 gate stayed unchanged. No candidate/graph census, accepted-proof replay, Lean/Python/controller execution, provider/log/archive/binary acquisition, or reference mutation occurred.
