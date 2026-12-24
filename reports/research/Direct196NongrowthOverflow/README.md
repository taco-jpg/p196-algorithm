# Exact mixed-source grammar before a two-step palindrome

**Status: 28 modules 和65 endpoints accepted; four original-source010/language modules 和7 endpoints await verification. P196 remains unresolved.**

Let S(n) be ordinary decimal reverse-and-add. For a positive canonical decimal word d of width L, let q(i)=d(i)+d(L−1−i). Define base(s)=s when s≤8, 和 base(s)=s−9 when 10≤s≤18. The value9 is treated by the separate neutral condition.

The new exact criterion states that S(n) grows in width 和 S²(n) is palindromic iff all three source conditions hold:

1. q(0)≥10.
2. Every adjacent pair a,b with a≠9 和 b≠9 satisfies base(a)+base(b)≤9.
3. Every interior coefficient9 has both neighbors0, or both neighbors≥9.

The original complete canonical source, symmetry, doubled odd midpoint 和 all physical carry semantics are retained. No width bound, independent port choice, all-high restriction or neutral-free restriction is imposed. The criterion describes the second output; the first output might already be palindromic. It does not assert actual196 membership or avoidance of this language.

## Mathematical proof

The existing reset identities give the target coefficient at every adjacent pair of non-nine coefficients. For a maximal nine-run, existing actual boundary formulas rule out opposite flank classes. Two low flanks must both be zero; an interior successor coefficient would then be18, so that run has length one. Two high flanks give zero on the interior 和 boundary coefficients at most9. This proves necessity 和 sufficiency for the full successor word, including both outer positions.

Maximal-run conditions reduce exactly to the local triple rule: a longer run sees an internal9 at each end, forcing both external flanks high; a singleton permits the zero-zero case. The high exterior 和 symmetry make every9-run internal.

After actual overflow, the intermediate outer pair coefficient is at most10. The existing exact palindrome criterion requires outer11 for its overflowing case. The second palindrome therefore belongs to the complete all-small case characterized above. Conversely, the high exterior condition forces the first actual overflow, closing the joint-event equivalence.

## Existing foundations 和 novelty

The proof imports existing PaperBandBudgets reset/run/boundary formulas, maximal-run existence 和 the original complete ordinary palindrome criterion. The older all-high adjacency classification 和 reset-only whole-word formulas remain prior results; this packet supplies their exact mixed low/high/neutral completion. No numerical search or graph census was run.

## Files 和 evidence

The historical20-module stage contained47 endpoint mappings. The accepted19-module baseline has45 audited endpoints at source b4ecd24e4efed2aeeb13fe465fd86a732c3428d4, with original receipt b0eb9317bad27bc4736e7201840eb21cb7fd3e7d. Its seven fresh official replays 和12 accepted reuses passed; original evidence is retained in source_history/accepted_gate_08. The additional IncomingNineNine module 和2 endpoints passed this canonical gate. Earlier5,8 和12-module receipts remain in their original source_history directories. Exact sources, dependencies 和 endpoint mappings are pinned in the current manifests.

Source checkpoint c6a5dac2adb59f1ceec62191ba5b5154dc247159 preserves the first four complete modules before compilation; later source variants 和 failed diagnostics will be retained. This source history is retained separately from the subsequent verification record.

## Two overflowing additions before the third palindrome

The three refinement sources retain the original full word q 和 its literal first successor. If that edge overflows into LocalSmallGrammar, then L>1, q(0)=9 和 q(1)≥10. The canonical wrapper derives this from two actual overflowing ordinary additions 和 a palindromic third output. It does not assume a first hit or claim this history impossible.

The stronger third-column theorem gives nextColumns(q,L,2)≠9. With s=q(1)−10, neutral q(2)=9 requires s≤4; otherwise r=s+1+base(q(2)) differs from9 和 s+base(r)≤9. Actual reflected carries 和 the physical width-three endpoint remain explicit. These three source modules passed canonical gate51648490216; the original failed variants 和 their diagnostics remain preserved.

## Coherent source nine-runs 和 sharpness

All four modules in this section passed canonical gate51650855267. For an internal original maximal9-run before the same110 terminal grammar, opposite-class flanks force a singleton. Two low flanks permit length at most2, 和 length2 requires both zero. A run of length at least2 with two high flanks requires both at most17. Every conclusion retains the original complete source 和 actual reflected carries.

The exact symbolic family q=[9,18]++10^k++[18,9], k≥1, has literal successor [10,8,10]++2^(k−1)++[10,8,10] in the grammar. Canonical realizability 和 the existing ordinary equivalence transport this to two actual overflowing nonpalindromic outputs followed by a palindromic third output, at arbitrarily large widths. This demonstrates a limitation of prefix-only exclusion; it establishes no196 membership.

## Incoming ancestry continuation

The seven incoming-prefix/actual-clock modules passed gate51655102618. Original receipt b0eb9317bad27bc4736e7201840eb21cb7fd3e7d records their strict compilation, official same-object replay 和 imported endpoint audits. Earlier receipt bytes are unchanged.

The new general inverse classifies every actual predecessor of prefix(9,a),10≤a≤18. Nongrowth forces outer4, second10+a/2 和 reflected carrya%2, witha≤17. Growth forces outer18 和 second a or the low alternativea-9. The extreme18 branch has an additional two-step01 predecessor chain, a forced third coefficient10, 和 canonical fourth/fifth-output consumers at every196 clock. The fixed29091007 first-hit-five control shows that the finite ancestry restriction alone does not exclude the branch.

## Exceptional nine-nine inverse

The new source reuses the accepted scalar decoder classification. Every actual9,9 successor has a complete source of width at least3. Its nongrowing source starts4,9 or4,14 with actual reflected inner carry1. Its growing source starts18,0 with either actual inner carry, or18,9 with actual inner carry1. The iff retains the full same source. The20th module passed strict compilation, official same-object replay 和 imported endpoint audits in the current gate. The third9911 consequence 和100/0100 consumers remain with their original owners.

## Complete original-source110 criterion — canonical verification passed

Five additional sources retain the same complete original coefficient word. `OriginalNineHighEmission` specifies every physical output coefficient by original nonnine pairs and maximal nine-run emissions; its four endpoints prove exactness and the edge formulas. `NineHighPrefixOverflow` derives actual overflow from the original9/high prefix. `OriginalSourceGrammar` then gives an exact predicate on the original coefficients, containing neither `carry` nor `nextColumns` in its definition. Its universal emission conditions are instantiated by total witnesses in the reverse proof.

`Direct196Nongrowth.canonical_two_overflows_third_palindrome_iff_original` connects that predicate to two actual overflows followed by a palindromic third ordinary output. The corresponding actual196 theorem retains the same original integer at each clock. A third endpoint excludes the first two ordinary outputs. These sources do not assert that196 enters or avoids the source language.

`SourceNineContacts` adds three necessary complete-word restrictions: opposite9-run flank classes have total at most18; two high flanks equal18 together; an internal run touching18 is a singleton with flank pair18/0,0/18,or18/18. The accepted earlier run bounds are reused.

These five modules contribute12 endpoints. The accepted exact scope is25 modules and59 audited endpoints. Their full inactive originals remain at [source checkpoint aecc25c9](https://github.com/taco-jpg/p196-algorithm/commit/aecc25c957788bd8b0ee4fdf06f26e7b7aeb8341). All twelve new endpoints passed the recorded strict compile, official same-object replay and imported axiom audit. The original low-double-nine exterior-context draft is preserved at [4ff5b858](https://github.com/taco-jpg/p196-algorithm/commit/4ff5b85814fd5436fbc08a847c1a0209bac2c959); its verification status is recorded in the later context section below.

The original20-module source/evidence and all repository reconciliation gates passed in [run51660302900](https://github.com/taco-jpg/p196-algorithm/actions/runs/51660302900); its final main push stopped when the main lease advanced. Verified reconciliation d5183a92c26ac2a2b1a1091c95db3766e5c60076 is handed to the canonical integration owner. Research publication and source verification are independent of that pending active-main integration.

## Low-double-nine exterior context — canonical verification passed

The same complete admissible original word, actual overflow, successor local grammar, 和 a maximal original9-run of length two with both flanks below9 force both flanks to zero. The new theorem additionally derives 2<a and b+2<L, 和 restricts the next exterior coefficients to9 or18. Thus the original context is [x,0,9,9,0,y], with x,y in{9,18}. It permits neighboring separate neutral runs and retains their actual carries; no extra width or internal-run premise is imposed.

The source is LowNineDoubleContext.lean, endpoint Direct196Nongrowth.overflow_before_small_grammar_low_nine_double_context. This additional endpoint passed strict compilation, official same-object replay and imported axiom audit. The accepted total is27 modules/64 endpoints; the earlier25/59 acceptance is preserved unchanged in accepted_gate_12. P196 remains unresolved.

## High/low nine-contact exterior context — canonical verification passed

For either orientation of an opposite-flank maximal original9-run, let p be the high flank and s the next original coefficient beyond that flank. If p>=15, the run is a singleton, s is not9, and the same original source satisfies p+base(s)>=19 and 2*p+base(s)<=37. The proof derives the physical exterior margin and excludes a neutral s using its actual carry before applying the accepted reset theorem.

When p=18 and the opposite flank is0, these inequalities give s=1 or10. Both orientations are formalized in HighNineLowContext.lean. These four additional endpoints passed the canonical gate. The low-double-nine result contributes one more new endpoint; together this batch adds two modules and five endpoints to accepted25/59.

## Actual-clock original-source110 adapter — canonical verification passed

OriginalFirstHit110 adds the single endpoint Direct196Nongrowth.one_entry_overflow_iff_original. For t>=2, its two canonical words represent the same ordinary196 orbit at t-2 和 t-1. Given an overflow from the later source 和 a palindrome at t+1, the earlier source overflows exactly when its own complete column word satisfies Original110Grammar. Canonical width/digit uniqueness transfers the complete actual successor word 和 its terminal carry.

The theorem is applicable at a first-hit clock but does not require first-hit minimality. It does not assume the earlier overflow or eliminate the preceding-zero alternative. It supplies a conditional grammar equivalence, not an actual-orbit entry or all-time avoidance proof.

The accepted27-module/64-endpoint gate is preserved at [receipt5329c2bd](https://github.com/taco-jpg/p196-algorithm/blob/5329c2bd49884103bd37a162702fc8ec24a751c2/reports/research/Direct196NongrowthOverflow/verification.json):27 source builds, two fresh replays,25 accepted reuses 和64 endpoint audits. This adapter imports only the already accepted OriginalSourceCanonical module.

This one new endpoint passed strict compilation, official same-object replay and imported axiom audit. The accepted total is28 modules/65 endpoints; the accepted27/64 receipt retains its original source identity in accepted_gate_13. P196 remains unresolved.

## Complete original-source010 language and exclusive actual-clock cases — pending native verification

This extension adds four modules 和 seven endpoints while retaining the accepted28/65 packet.

- OriginalNongrowthEmission describes reset cuts using the last original nonnine coefficient or an entirely neutral prefix. Its two endpoints bind reset cuts 和 nongrowing emissions to the same actual word, including physical boundaries.
- OriginalNongrowthGrammar defines Original010Grammar entirely through original coefficients 和 reset data. Its endpoint proves equivalence with actual first nongrowth 和 the complete local grammar of the same width-L successor.
- OriginalNongrowthCanonical supplies the canonical third-output criterion, its ordinary196 orbit specialization, 和 one_entry_nongrowth_iff_original at the supplied predecessor clocks.
- OriginalFirstHitLanguages combines the 010 adapter with accepted one_entry_overflow_iff_original. Its endpoint one_entry_original_grammar_cases gives exactly one of Original010Grammar or Original110Grammar, with the negation of the other included in each branch.

The exclusive cases retain the same actual canonical words at t-2 和 t-1, the supplied later overflow 和 the palindrome at t+1. The earlier carry is derived to be zero or one from the original canonical word; no earlier-carry hypothesis is added. First-hit minimality is not required, 和 the preceding-zero alternative remains present. This does not classify the whole first-hit frontier or establish actual196 entry or all-time avoidance.

The accepted28-source/65-endpoint gate is preserved at [receipt2bd9b0b9](https://github.com/taco-jpg/p196-algorithm/blob/2bd9b0b93a8ff4bca367591a9df39d8e4ef66748/reports/research/Direct196NongrowthOverflow/verification.json):28 source builds, one fresh replay,27 accepted reuses 和65 endpoint audits. OriginalFirstHit110 remains unchanged.

These seven new endpoints await strict compilation, official same-object replay and imported axiom audit. The prospective total is32 modules/72 endpoints; the accepted28/65 receipt retains its original source identity in accepted_gate_14. P196 remains unresolved.
