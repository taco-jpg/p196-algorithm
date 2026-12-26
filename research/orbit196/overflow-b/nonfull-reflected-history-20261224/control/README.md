# Verified ordinary nonfull-B width +1 control

P196 remains unresolved. This is a new ordinary first-palindrome example, not a member of the orbit of196.

Seed991893080060080 has the exact ordinary trace

```
991893080060080
1071953160458279
10800493774049980
19794541513450781
38499973028000572
66000055066000055
121000121121000121
```

The final value is the first palindrome. Canonical widths are15,16,17,17,17,17,18; actual carry bits are1,1,0,0,0,1. At step5 the COMPLETE coefficient word is B_4 ++ [0] ++ B_4, where B_m=[11,11]++0^m++[11,11]. Thus its width is17=2m+9. Every source at k=0..5 passes the existing FwdW3 guard on that SAME canonical word. Every value k=0..6 is divisible by11 and has the same modulo9 residue as orbit196 k.

These exact finite-history, guard and congruence conditions cannot by themselves imply the generic bound L>=2m+10. No late actual196 entry or arbitrary-depth ancestry is asserted.

## Verification

The13 endpoints are in namespace Direct196Overflow.NonfullBDeltaOneControl. Exact source SHA2562a8adf0595686321e906357936acd4db0e8f219b1c3090675d9f2badb72e6246; object SHA256faea529a39ec0131a6c7903522d382b87ca362cd7a0d04db6263d43dfdb78287.

Original Lean4.19 compilation exited0; official `lean4checker DeltaOneControl` replayed the SAME object and exited0; a separate imported13-endpoint audit exited0. Only the two canonical-representation endpoints use propext and Quot.sound; the other11 use no axioms. Raw commands, logs, limits and hashes are preserved here. No sorry, admit, custom axiom or native_decide is present.

Independent read-only semantic/evidence review passed: original ordinary definitions, all clocks/widths, complete B word, same-row guards, exact residue scope, source/object/log identities and imported dependency keys were checked. No compiler or replay was repeated for that review.

The original receipt's field source_commit denoted the accepted dependency baseline b22aec9e, not this new source. It is preserved unchanged as verification.original.json. The corrected receipt names it dependency_source_commit; this publication commit and exact source hash bind the new result.

Snapshots use `.lean.txt` outside the active registered build. Restore `.lean` filenames to reproduce. Standalone compilation/replay/audit is complete; canonical registry integration and verify.py --changed remain separate.
