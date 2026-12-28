# Retained one-six-fourteen-eight return obstruction

**SOURCE_ONLY_UNCOMPILED. P196 remains UNDECIDED.**

Source core: `e655c30867c3139a776cac8c593e91aa14cd0bb2`.

## Mathematical candidate

For any canonical actual orbit state of width at least5, the proposed `actual196_two_thirteen_third_le_eleven` proves that prefix[2,13] has third column at most11. Its immediate predecessor is nongrowing with SAME actual prefix[1,6]. The existing high-third bound gives predecessor third≤15; the paired no-growth carry equation then gives current third≤11. The bound is11, not10: the local cell x15 with reflected incoming bit1 permits11.

The proposed `actual196_ten_five_eighteen_impossible` excludes the a0 arm. A nongrowing predecessor would require the impossible NgCell(x,0,1,18,a,b). A growing predecessor has initial source columns9,15 and third output at most15.

The proposed `actual196_ten_fourteen_eighteen_nine_impossible` excludes the a1 arm. It forces the SAME nongrowing actual predecessor[5,7,9,4]. A growing incoming step for that profile would have reflected fourth contribution at least6, contradicting4. Its nongrowing incoming step gives actual[2,13,14], contradicting the new bound11.

Task32 supplies both predecessor arms[10,5+9a,18,9],a≤1, for actual[1,6,14,8], with width≥6 and SAME actual predecessor widthW−1. The final proposed theorem `actual196_one_six_fourteen_eight_impossible` applies the two exclusions separately. No branch is removed without a proof.

## Scope and reuse

Four public endpoints; full raw type bytes181,192,220,218; caller counts7,8,9,9. All four public and expanded/raw maps are preserved. The imported audit supplies all four exact calls and axiom commands.

Thirteen private utility declarations are literal Task31 reuse, with no new mathematical credit. Task31 is not an import. The only unaccepted direct imports are OneSixHighThirdIncomingBound and Task32; both import only accepted Foundation and Prefix. The three-module minimal execution slice is distinct from the31-module research backlog.

The retained later-cut idea was supplied by v1 and explicitly reserved for Root. Root formalized both branches and added the reusable[2,13] third-column bound. Native117 owns the supplier high-third whole-source review; Root is handling Task32's independent review; R134 will review this new source after current runtime control.

## Verification and remaining obligations

Returned source/API and literal-donor checks:64/0, plus four actual dependency Git leaf bindings. Bounded scalar enumeration supports the new local arithmetic statements but is not a Lean proof. No Lean process has run for this source. Independent source/API review, strict compilation, same-object checker and full imported-type/axiom audits remain required. The existing native122two-target workflow scope remains unchanged.

Run `node research/checkpoints/actual196-one-six-fourteen-eight-return-obstruction/check_source.mjs` in a repository with the declared immutable commits to reproduce the64 author checks without executing Lean or querying original artifacts.
