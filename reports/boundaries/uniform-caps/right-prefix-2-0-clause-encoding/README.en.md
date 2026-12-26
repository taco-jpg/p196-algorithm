> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/reports/research/AAECRightPrefix20Encoding/README.md). The [preserved original](README.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Original Right228 prefix20 clause encoding

## Accepted statement

The new module `P196.UniformCapGluing.RightPrefix20Encoding` gives an exact Boolean encoding of the accepted necessary fourth-coefficient condition at the original rotation0 root.

For bounded third/fourth coefficients \(y,z\le18\), with first coefficients fixed to \(2,0\), all58 clauses hold if and only if `Prefix20FourthAllowed y z`. For every other bounded first-two-coefficient pair, each clause is satisfied by its unchanged head guard.

The physical endpoint `right228_prefix20_clause` derives each clause from `Right228 R 0` with every actual row of length at least5. It uses root cells0..3, preserves all228 original transitions and the closing227→0 edge, and reuses the accepted fourth-family theorem. It does not assert cap existence or permit omitted physical constraints.

## Literal convention

Identifiers1..5,6..10,11..15,16..20 encode the four coefficients \(a,b,y,z\), respectively, with least significant bits first. Positive literals mean a true bit; negative literals mean a false bit.

The common head guard is `[1,-2,3,4,5,6,7,8,9,10]`, which is false exactly when \(a=2,b=0\) within the bounded coefficient domain. Eight15-literal clauses exclude thirds11..18 under that guard. Fifty20-literal clauses exclude the remaining forbidden pairs with thirds0..10. Total:58 clauses and 1120 literal occurrences.

The source includes finite kernel proofs of the counts, nineteen fixed-head rows, their bounded equivalence, the head guard, and the physical adapter. The existing fourth-family proof is imported verbatim.

## Actual verification

- Source SHA-256: `f909d9009ae37f898849f1de8b9dc394f5912e3e396ccc1e288ee5aab84414d7`.
- Native compile: exit0,41.008400907seconds.
- Official same-object replay: exit0,55.366629143seconds.
- Accepted827136-byte object SHA-256: `cf84782903d9fcb0e8c33bae919691d79fa2bc7412bfe65855a5114bc29e02e3`.
- Actual report SHA-256: `c726e33d9031f406a31fcf24de749e4b05456ee5068391036f1b9f468388b115`.
- Four public endpoint inventories contain only `propext`, `Quot.sound`, and, for the imported physical theorem, `Classical.choice`.
- All108 accepted source/object pairs independently rehashed unchanged; zero dependency rebuilds.
- Official Lean4.19.0 compiler and checker identities match the unchanged strict gate. No warnings, skipped replay, unproved premises, or new axioms were introduced.
- Root independent actual review: `5e9e46e459b047f6ae0f3ca6a0cab9e07be3d1068108e326988010d16ea18491`, Git `5fa52a577ceb65bd374b2cdad5d366456c095db0`.

## Scope

This is a proved bridge from an existing physical restriction to concrete solver clauses. The subsequent model append must preserve every clause of its exact parent model and independently verify the actual identifier mapping. No solver result, cap witness, or P196 verdict follows from this encoding alone.

## Persistent evidence

Complete source/object bundle: [P196_RightPrefix20_Encoding_Verified_000001.tar.gz](https://chatgpt.com/library?file_id=libfile_88d320fba6788191880ec93bbadefa80&account_id=personal),16,132,732bytes, SHA-256 `dbdda6bc2b79ea4db98348a935cc797fdb363d854314954590b3de904b757f36`. The32 outer entries and 216 nested entries retain all109 selected source/object pairs.

`RightPrefix20Encoding.lean.txt` is the exact accepted source. `text_evidence.zip` contains the complete textual records and both actual independent reviews; SHA-256 `f235bc2e8dc8770f5560033da83c1f84156f4ea4c6dbf7f13900d9e8be4f0963`,125,593bytes. Native objects are in the Library bundle. Canonical integration is tracked separately; this report does not claim a whole-repository rebuild or a P196 verdict.
