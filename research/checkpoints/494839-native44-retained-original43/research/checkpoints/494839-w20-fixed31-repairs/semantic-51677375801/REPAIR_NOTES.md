# Fixed31 finite proof repairs

Status: SOURCE COMPLETE; INDEPENDENT REVIEW AND CANONICAL VERIFICATION PENDING.

These three source candidates address the complete original-source diagnostics from run 51677375801, job 159744143644. The diagnostic checked the unchanged source commit c1358f81037671b62473cb23d9722cb4cc7863ca after the original failed run 51673925052. The actual diagnostic intake is pinned as Git blob 31de24433eac70ce47b9c215a0b81f8ed9bf9d1b.

## Changes

The phase47 predecessor proofs first derive the actual outer quotient zero from their existing first-coordinate equality. Nat.mod_eq_of_lt then removes the relevant modulus. Each subsequent already-bounded high quotient is explicitly split into zero or one and substituted into the existing coordinate equality. This preserves the same a/z/x/y/c variables and every original coefficient bound.

The phase46 predecessor proofs explicitly derive the original outer quotient one from the small second-coordinate target. Subsequent third/fourth/fifth classifications substitute only the existing high-quotient bits. In the fifth classification both the third and fourth coordinate equalities are retained, so an impossible earlier x/z combination cannot introduce an extra y alternative.

The sixth-coordinate upper/lower proofs and the shared47/48 classification normalize the existing inward quotient before omega. Their numeric equations are changed explicitly to preserve the exact dst.getD atom. No new coordinate, independent carry, input bound or predicate is introduced.

The D14 final proof additionally splits its already-proved four w alternatives before the original c/d bit cases. All four published alternatives remain unchanged, including the w=9 wrap branch with d=1 and the w=11 branch with unrestricted binary d.

## Exact diagnostic coverage

- Terminal48C5BackFinite: thirteen emitted errors at ten source locations, including all repeated branch failures.
- Terminal48D14BackFinite: four errors at lines61/63/65/90.
- Terminal48D5BackFinite: fourteen emitted errors at ten source locations, including all repeated branch failures.

The full site lists and original stdout pins are recorded in STATIC_REPAIR_AUDIT.json.

## Preservation and verification limits

The performed static comparison confirms that every public/private statement header, all private adapter bodies, imports, namespace, options and axiom-print commands remain byte-identical to the original. Only the ten diagnosed public proof bodies change. The original sources and exact textual diffs accompany the candidates. No source compilation, official replay, endpoint axiom audit, variable-domain census, solver or ref update was performed.

These edits are not a compiler PASS. The original failed and diagnostic costs remain evidence attached to the original source attempts. In particular D14 used 290.458384956 seconds in the original attempt and 340.914343182 seconds in the diagnostic, for 631.372728138 seconds total. The candidates have no observed compile/replay cost yet. No prior output, ledger key or resource cost is manufactured or reset.
