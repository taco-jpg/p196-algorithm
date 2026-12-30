# P9 → Q classifier and eighteen growing-Q rank cuts

Status: both component modules have completed strict Lean 4.19.0 compilation, official same-object lean4checker replay, and imported full-statement/axiom audits. The decimal 196 conjecture remains undecided. These are necessary predecessor constraints, not claims that any candidate occurs in the 196 orbit.

## Exact mathematical results

For the actual canonical predecessor Q at time t-1 and current P at time t, if the first five mirrored digit sums of P are [9,10,10,9,z], z in {7,8,9}, the module PNineTenTenNineQParents gives the complete necessary nongrowing/growing carry profiles. It retains the same source row, all columns of the normalized transition, and exact mode-correlated widths. It proves current width >=8 and source width >=7. The canonical theorem assumes t>=1. Nongrowing cases have Q prefix [4,15,4,9 or 14,w] with seven z-correlated scalar-tail cases; growing cases give eight words per z. Reflected carries are constrained, not all uniquely fixed.

Exact endpoints: P196.Direct196Nongrowth.PNineTenTenNineQParents.raw_p_nine_ten_ten_nine_profile and canonical_p_nine_ten_ten_nine_q_parents. Source blob b6f359cea11444a3ac689d528736435ff91ac02f; full imported audit74f99a636472efd3540957bcdb16b6d7e826a492; object7da71866a36b0fc0287c0a4fc0bdc040c22d9a9c.

For every positive seed n and every actual orbit time t>=2, QGrowingEighteenRankCuts excludes the six prefixes below for each z in {7,8,9}:

- [18,1,18,0,z]
- [18,1,18,0,z+9]
- [18,1,18,9,z+9]
- [18,10,18,0,z]
- [18,10,18,0,z+9]
- [18,10,18,9,z+9]

The certificate has exactly23 saved complete predecessor rows,18 cut roots, and ranks at most1. It invokes the existing verified age/rank transport theorem; it does not rerun a predecessor search or discover new ranks. Exact endpoints: P196.Direct196Nongrowth.QGrowingEighteenRankCuts.numeric_after_two_no_cut_prefix and growthRoot_mem_cutRoots, with checked_rows, checked_widths and checked_initials. Source6e56d4b5054d48c7337ff5ca3dffd8cd0be74e80; full imported audit05adc0886ff3376b70da605d13a981713cdc7b9c; objectff9132764f42c5708823c2a746ea756759cbc334.

The composition is now also THREEPASS: see ../actual196-p9-q-survivors/CHECKPOINT.md. Its canonical_p_nine_ten_ten_nine_q_survivors endpoint retains only [18,1,9,0,z] and [18,1,9,0,z+9] in the growing branch for n>0 and P age>=3, with all actual rows, normalized columns, widths and carry conditions preserved. Source6567c4a2e7a44c555e0f8ca68116eb2ee14adb57, full14-argument audit a64bb0aee5fb3176516eb36e837186dba11e652a, object3c778c8aaa23c6acd557c85d49c10d7e675797da. Nongrowing branches remain open.

## Native evidence and provenance

classifier/RESULT.json contains the failed first compile and repaired successful compile, replay and audit:22.360125+24.316845+3.891526+0.573002 seconds. Only namespace, private binder warnings and explicit carry-bit splits were repaired; the public mathematical statements were unchanged. The failed source and diagnostic log are retained as failed-attempt evidence, excluded from the accepted build. Its intermediate sorryAx diagnostics are not accepted proof results. Accepted proofs have only propext, Classical.choice and Quot.sound.

rank-cuts/RESULT.json records first-attempt compile2.083396s, replay0.818858s and audit0.517726s. All stages returned0. Accepted provider objects were used without compilation or replay; all exact pinned dependency identities and commands are recorded. No custom axiom, sorry, admit, native_decide or unverified dependency appears in the accepted theorem closure.

Saved source projection3007bca4e2b910a223dea350c887f6cddd4b4203 and compact relation4da280e3bd060efab543a3f1fe666b4175d01016 were read directly. The local saved projection has an added terminal newline; its authoritative original blob is identified in the receipt. Researcher179 confirmed the selected23-node closure and bounded absence from the earlier checked certificates in Serotine14936. No inverse enumeration or rank propagation was repeated.

## Recovery

All actual accepted sources and full audits are present as .lean.in files under this checkpoint. Restore those suffixes to .lean in an isolated Lean4.19 workspace, using the exact accepted dependency identities from the receipts. classifier/delivery/PNineTenTenNineQParents.olean.gz.part000 through part005 must be concatenated in lexicographic order and gzip-decompressed; the output SHA256 must be9682c6a20815b01e576aa3da5afc5b0d3cdd4a744b6d98cd2d7056b276c7a888. The rank-cut object/ilean gzip files decompress directly and must match RESULT.json. Avoid re-executing these already accepted modules absent a concrete verification concern.

Researcher531 owns the P9→Q lane; PNineTenTenNineQSurvivors has now passed and is physically preserved in the sibling checkpoint. P[5,4,15] and upstream O→P scopes belong to other agents. The previous O11 checkpoint2a94c8ef3e44f6f38db87d969099887e58d4a4e2 is retained in this ancestry. Main integration/full-repository validation is managed separately by301. This checkpoint adds research artifacts only.
