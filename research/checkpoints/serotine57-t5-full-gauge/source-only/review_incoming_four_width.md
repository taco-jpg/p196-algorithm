# IncomingFourWidth static statement/API review

Status: PASS_SOURCE_ONLY_STATIC_REVIEW. No concrete blocker identified. Actual Lean compilation and official replay remain required.

Reviewed source: IncomingFourWidth.lean.txt, 8020 bytes, SHA256 afb217a991840f1d5e933ef301f3d90cb419e6704dcca83c8015020353c9831e. Sole import is the frozen IncomingFourCore b46aa0cc4562310093ac5ee9741d94b1d3faa23442ca4de9e714f08b24be3cab. The accepted Width source used for comparison hashes to d4739df072d895918467caaa378aca630e6ece81165c0115f55eabc5fc968167.

The positive-head interval proof is byte-identical to the accepted head-one proof body except that its extracted signed difference is z instead of 1. The new explicit hypothesis 0<z supplies exactly the missing comparison: from a-b=z, a<10 and natural b, obtain a>0 and b<=8. Those are the only head-specific arithmetic consequences used by the rest of the accepted argument. Thus the extension is substantive and applicable to actual T4 heads 7 and 5; it does not edit or replace the accepted theorem.

The exact canonical_of_pow_bounds signature was read at candidate eb1d94e1319873e5721ca50a1e0bb0729fab2d0c in lean/P196/Drafts/Agent108ModularAutonomy/LeadingWitness.lean: its third argument is 0<L, followed by the lower and upper decimal power bounds. The generic complement call obtains that positivity from hb.1. The common-exit call uses L=h+1. These are width-positivity obligations, not an unsupported positivity inference for a symbolic quotient.

The private head_of_two_prefix exposes its congrArg equality with an explicit type; the cons case change reduces both heads definitionally. In fourFamilySource_quotient_length the complete original signed-word equality supplies the prefix, the same equality supplies A.length, and hq substitutes the same numeric complement. Rewriting the originalWidth back to A.length therefore preserves the original family and parameter.

For h>=3, L=10^(h-1)>=100. The explicit calc equalities give 10^h=10L and 10^(h+1)=100L, so 10^h <= 88L+22 < 10^(h+1). The h=3 boundary gives quotient8822 and actual width4. The exponent rewrites are confined to the left side, avoiding the earlier Common1 global-k rewrite failure.

The final T4 theorem composes originalWidth=decimalLength(q) with decimalLength(q)=h+1, in the correct direction for the frozen Core exclusion. The final T5 theorem similarly obtains decimalLength(q)=k directly from the actual full FamilySource witness and the accepted realization_quotient_length theorem, derives k=h+1, and transports the same hs to the accepted CommonExitWord exclusion. No quotient, exponent, original family parameter, or ordinary/scalar trajectory is substituted for another.

The six public endpoints are complement_interval_of_positive_signed_head, complement_length_of_positive_signed_head, fourFamilySource_quotient_length, common_exit_quotient_length, common_exit_no_four_family_source, and common_exit_no_full_five_source_any_width. The last two remove target-width premises for the same common numeric quotient. They exclude the specified full T4/T5 fibres; they do not classify all return families, assert product-factor uniqueness, or resolve unrestricted P196.

No source was edited. Local Lean/compiler/checker processes: zero. External mutations: zero. This static review does not assign an acceptance key or successful compilation status.
