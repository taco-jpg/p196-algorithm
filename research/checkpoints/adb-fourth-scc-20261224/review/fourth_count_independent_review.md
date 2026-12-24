# Independent review: transparent fourth-coordinate count

## Verdict

**PASS for the supplied source 和 recorded provenance.** The54-entry original dependency binding is verified. The exact foundational sources were read, resolving the earlier restoration gap. This review performed0 compilations,0 kernel replays,0 solver queries 和0 graph regenerations. Canonical repository integration remains pending.

## Exact theorem 和 count

`NeutralNineCap.TransparentFourthCountSplit.fourth_counts` proves `(List.range 19 |>.map countRow).sum = 1005`. Each `countPair a x` counts `w=0..18` satisfying `keep1 a x && outScore a x w == 5 && inScore a x w == 5`; the outer sums range over `a,x=0..18`.

The unit is a relaxed local triple for the second, third 和 fourth coordinates of an even row. The preceding formal pair count is121, so the original domain contains121×19=2299 triples. The count1005 removes1294 triples. It is neither a count of complete physical cycles nor a percentage of progress toward deciding P196.

The19 row modules contain361 private pair lemmas covering every(a,x) exactly once. Each pair uses ordinary Lean `decide`; row proofs unfold the exact definition, rewrite `List.range 19` 和 add their pair counts. The final assembly imports those19 rows, rewrites the same range 和 adds their results. The literal row totals are:

```text
0,0,0,69,8,117,40,162,0,0,45,109,86,23,107,78,161,0,0
```

Their sum is1005. The explicit `keep1` conjunct excludes inadmissible pair keys despite rank-table defaults of5. The bounded w range restricts every lookup to its19 explicit entries. The failed guessed pair control 和 old unfinished monolithic count remain separate from the accepted split proof.

## Physical scope

The recovered `TransparentStep` definition is a **fixed-cut neutral9 interface**. It requires actual low/high normalization exits 和 the complete shifted equality `Z++[9]`. The recovered `Cycle` fixes `g=e=1-t%2`, right exit pattern1001 和 the original4m-row closing edge. Equivalence to arbitrary `First228` or entry from seed196 is outside this result.

The fourth-support endpoint requires positive m, that Cycle, initial width≥4, initial head0 和 coefficients≤18 on every actual row below4m. It concludes both ranks equal5 on every even row. The adapter derives R,T from the actual omitted suffixes of the same physical edge pair before relaxing them to binary values.

The proof retains the complete even-row cycle of length2m, including its last edge back to row0. Incoming support at row0 uses that closing edge. Rank monotonicity around the finite return forces equality; the checked local implications permit equality only at5. A shorter temporal period is never assumed.

The HeadCycle `all_lengths` 和 `bounded_monotone` proofs have the stated contracts. The exact ThirdCertificate `keep1`, ThirdCount121 theorem 和 ThirdCycle support proof were inspected. The54 source/object entries from suffix_root, second_cycle, second_singletons 和 third_support match the original dependency manifest.

## Recorded evidence

The count manifest matches89/89 entries. Its21 source/object pairs have21 recorded successful official replay exits. Twenty original build exits are recorded as0. Row11's original build log ends after its axiom report, so that build exit remains unobserved; its existing object has a separate successful replay. The19 rows 和 final assembly print axiom-free status.

The fourth-support manifest matches75/75 hashes 和 sizes. Its16 accepted modules have16 successful replay records. The earlier empty Rank7 replay remains preserved alongside its successful retry. Saved graph literals contain2299 distinct triples,121 pair keys 和4520 edges. Lean rank tables match the saved masks exactly; the graph was not regenerated.

These are reviews of existing receipts. They do not create a canonical replay key or replace the unchanged repository verifier. Historical base 和 row03 compilation lacked explicit CPU affinity, as already disclosed.

## Publication status

The public [count record](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8040148867) identifies private archive bytes rather than a public source commit. The [support record](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8038769494) identifies the exact physical-support source/object. No later count integration was found in the inspected71 comments updated after the count publication. The observed default-branch NeutralNineCap directory contained16 files, with0 Transparent modules.

Canonical integration still requires the applicable unchanged gate, accepted source/object/replay provenance 和 the current main owner's coordination. Surviving relaxed triples still require full physical compatibility. **P196 remains UNDECIDED.**

The companion JSON records exact identities, counts 和 qualifications. Earlier evidence files are preserved unchanged.

