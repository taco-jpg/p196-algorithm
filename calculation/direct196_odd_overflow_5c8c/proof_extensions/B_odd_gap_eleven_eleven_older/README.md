# One-older-row obstruction for the new eleven-row pump

SOURCE_ONLY_UNCOMPILED. Two modules, full4 + full3. This packet addresses the exact m=25+10*k family supplied by abe74ccca586c5e9d8fc88b4544c0bf2e82c1a3e.

## Uniform conclusion

Every complete oldest word in the selected family begins [2,10,14,5,1,17,0] and has length 58+20*k. Neither possible predecessor growth can emit this seven-prefix. The nongrowing raw counts are [1,1,1,1,1,1,1,0]; the growing counts are [1,2,4,8,2,0,0,0].

The complete nongrowing path through six columns has inputs [1,5,7,2,10,18] and ends at State(0,1,0,-1,true), where output0 is impossible. The growing path through four columns has two raw copies of State(1,1,0,9,true), where output1 is impossible. Multiplicity is preserved; no deduplication or forward-table pruning is used.

The result rules out a single additional admissible predecessor for this particular family. Other eleven-row paths are not classified, and no original196 ancestry is asserted.

## Physical-width attachment

actual_single_row_prefix_member is a reusable public producer for an arbitrary supplied output word. It preserves the SAME admissible source q at its own width W, uses actual_initial and the full-width actual transition/emission APIs, constructs the original ProductColumn, and invokes productStep_complete.

admissible_oldest_prefix_impossible retains the actual carry bit and rejects both alternatives. The whole-word endpoint oldest_word_no_admissible_predecessor assumes only admissibility, the exact nextWidth equation and the complete target map. Since the target length is58+20*k, the needed source-prefix room is derived before any map coordinate is used. No fixed sample width or extra growth premise is imposed.

## Data and ownership

The uniform word reads index10 from the original prefixInputs, loopInputs and suffixInputs of BOddGapElevenElevenData, then reflects the concatenated half. The complete words agree with both supplied ordinary instances at m25 and m35. These comparisons do not replay their numerical histories.

The broader eleven-row graph belongs to root. The new pump's parameterized Run/centre/ordinary proofs belong to repo_survey. This packet neither copies those proofs nor re-enumerates the graph. Its input JSON and literal Lean data were authenticated from complete actual added patches after ordinary file reads returned 404.

## Verification status

The two source bodies were preserved at 05272ee5c1c9dbda48603817797a05057a105a1d before the metadata append. They remain byte-identical.

The final one-row calculation uses 19 distinct row queries, 722 candidate pairs and 22 retained row arcs. All raw layers, parent indices and exact inputs are saved. The preliminary one/two-row twenty-prefix diagnostics are also retained and labelled separately. Author source checks pass 28/0; complete public declarations and imported audits are included.

No Lean compiler, kernel replay, native run, original endpoint or ref action occurred. Independent review and native verification remain pending. This is not a native cohort or current I-scope change.
