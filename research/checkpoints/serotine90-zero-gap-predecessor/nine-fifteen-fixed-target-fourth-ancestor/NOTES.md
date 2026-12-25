# Fixed coefficient9/15 target: fourth-predecessor obstruction

Status: SOURCE_ONLY_NATIVE_PENDING. The complete Lean source is 234f7aeaa514df3b858cae14fcdfc8c30afd19aa; native compilation, full imported audits 和 first official replay have not occurred.

## Exact conclusion

The public20-argument theorem `nine_branch_fixed_target_has_no_four_predecessors` takes four actual admissible rows q,a,b,p, their three width equalities 和 full finite joins, p of width48 with clock0 和 p1=9, 和 the complete fixed target `nextColumns p 48 = sharedRow 0` on all48 entries. It returns False. Q,A,B 和 all three earlier clocks are unrestricted inputs. Both fourth-entry alternatives p3=4 和 p3=9 are preserved.

The public17-argument core theorem `growing_then_three_nongrowth_fixed_target_impossible` handles the derived clock pattern G/NG/NG/NG at widths47/48/48/48. Both public types are stored in e37dd45147863437d9ccc16ccd9c5b3a6eaf711d; the complete two-endpoint imported audit is 6771d666ab93eed0cab84636ed8a9b3e1dc80219. Total explicit arguments are37.

## Derivation

1. Reuse accepted f9e170b0's complete predecessor support exactly once. The growing b alternative has the six G/NG states supplied by current_gaps in687cbdd. Physical delayed reflection is retained. The nine collar preserves these six; the suffix4,8,7,5 has frontier sizes8,8,4,0. Therefore b must be NG48.
2. The retained coefficient-nine branch fixes b's first three coefficients2,4,17. A growing a would have a0=11, from BOTH its outer emission 和 its reflected terminal carry equation. Output4 at the next column leaves a1=2 or11; its next delayed digit is at most3, so output17 is impossible. Therefore a is NG48.
3. The outer a→b equation gives a0=1. No positive nongrowth row emits outer1, forcing qG47. No extra incoming clock is assumed.
4. A nine-component actual carry state records q's previous coefficient 和 the paired low/high cuts of q,a,b,p. The direct finite transition reads the same four rows, with q's reflected digit delayed by one. The20 literal tables contain336 distinct states; the nine closure stabilizes at130 states at cuts14–17. Source/data correspondence is complete in 29bd85697008347ef3b863d092d91cd56d9453a3.
5. At cut23, only six states remain. Every one satisfies pLow=pHigh. For the actual width48 p row these are carry p23 和 carry p25. The two central carry recurrences force carry p24=carry p23, so the central emitted sum is twice one decimal residue. The target coefficient11 is impossible.

The proof does not store52,929 complete row proofs. It uses finite local scalar certificates, actual-row transfer lemmas, two forward inductions, accepted prefix support, 和 the central parity contradiction.

## Finite evidence 和 prior work

The original complete backward-frontier checkpoint is9bd597ca5d9065b7ebd251c39e9de910fb50bcc6. Its full counts are1→610→11,430→52,929→0, with both candidate predecessor widths tested at every unrestricted depth. Those numbers remain computational evidence; the Lean proof above independently proves the fixed-target emptiness without assuming the enumerator's soundness/completeness.

The exact direct four-layer generator is d6156025061ac5ea56aa84107d66633d7a1fe46b 和 its full data/checks are7ed87bd5b0b2e242caedb8802e55e0b3a4546560. Forward generation 和 the independently derived inverse scalar construction agree on all22 stages,396,112 bounded cells. The final six tuples, all20 source tables, the five two-row closure checks, 和 the a-growth scalar cases are preserved in the source-binding artifact.

The earlier positive history source c444d8aec474c8c0bb8827fa3717b5a9da003568 has two predecessor controls with both p fourth alternatives; root independently reviewed it in faf475735fb13f81c9f29be5b2523ff83e802f08. This new obstruction is consistent with those controls: their oldest row has no further incoming edge. The first c444 native attempt failed on two unavailable congrArg2 calls; its original evidence is d6771b1c7f27dc7e57e7c634dafd49c3d5b9ef2f. The repaired provider source is1e03ee21a779074500e8306462c797a8c8b69c81. Its successful original native evidence is still pending.

The alternate17/16 suffix 和 current_gaps' j47 divisibility control are outside this fixed target. No broad enumeration or duplicate alternate-target proof was performed. The bG four-column source ownership was transferred explicitly by current_gaps before authoring.

## Status 和 boundaries

Only the repaired1e03ee21 literal target definition 和 accepted f9e's support theorem are imported directly. Neither pending d7b169 nor pending family_complete is used as a theorem. The target was selected from the latter's literal computational family; the new source is independently fixed to explicit sharedRow0.

Width48 meets the separate late first-hit width threshold recorded in678fdd99. That threshold comes from time100 和 first-hit t≥110, not from k≥50 alone. This theorem has no age or actual196-membership hypothesis. It is a fixed-target ancestry obstruction, not a global9/15 exclusion or a proof of P196.

There are no sorry/admit declarations, unjustified axioms, native_decide, unsafe implementations, native runs, replays, controller edits, ref changes, binary downloads, or original-log acquisitions in this task. The source is complete but still requires the authorized native gate. The inherited Foundation/API types were checked against exact source; the transfer construction follows the already accepted6dd implementation.

## Exact parent-source API repair

Compatibility record a25ac70a7f080d7a50558b09ec5440151018697b has15 PASS checks. The full forward/inverse delta c98986287bab9de6f9b0319806b399c8b1a4e5c5 inserts one private elementary addition-equality lemma 和 replaces exactly two congrArg2 calls. Every literal digit, row, numeral, the full Bool/69 public declaration 和 its entire proof body are byte-identical. The certificate source378eb825, its17/20 public signatures 和 both imported audits remain unchanged. No accepted input has been reexecuted. The failed original artifact is not a custody donor; successful producer fields remain null.

## Deterministic substitution repair requested by the source peer

The current source is234f7aeaa514df3b858cae14fcdfc8c30afd19aa. Exact reversible delta76794a317613411fb9d10e10a658fa40bc343162 replaces both bare subst B calls with subst hB 和 the bare subst A call with subst hA. Naming the proved equality prevents selection of an earlier width-link equality. Exactly three occurrences change; all other source bytes, both public types, all tables, the full imported audit 和 mathematical scope are identical. The final subst Q remains unchanged. Earlier378e references describe the historical source. Zero's independent32-check source review passes after the three named substitutions; native acceptance remains pending.

## Completed independent source review

Zero's full32-check PASS is a73680d6b27148d691b29b3d62d92681e26a9a61; its complete mechanical/reproducible record is cbcf8e1241da495dce612c802306c8a38a2e72f7. The verdict is anchored to exact source234f7aeaa514df3b858cae14fcdfc8c30afd19aa, both full17/20 types 和 the complete imported audit. All396,112 stack candidates 和2,432 pair candidates satisfy the finite source certificates. Every actual cut, delayed port, induction bound 和 named-width substitution was reviewed. No further correction is requested. No native run, replay, controller execution, payload/log acquisition, or ref mutation occurred in that review.
