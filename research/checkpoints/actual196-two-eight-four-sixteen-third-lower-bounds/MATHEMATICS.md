# General actual third-column lower bounds

Status: SOURCE_ONLY_UNCOMPILED.

## Actual [2,8]

Keep the actual canonical predecessor at clock k-1 and the complete next-column join. If it is nongrowing, the first two even columns force source prefix [1,4,t/2], where t is the current third column. The accepted Actual196OuterOneGlobal.actual196_outer_one_tail applies to that very same canonical predecessor. Its positive-second-column clause gives 4 <= t/2 + 2, hence t >= 4.

If the predecessor grows, the head relation forces source head11 and low carry1=1. The literal growing_two_second helper gives source second6+9a and low carry2=a, with a=carry(L-1) and b=carry(L-2). The third emission contains (6+9a+b)%10. The four explicit bit cases in the new Lean remainder lemma show this term is at least5. This branch therefore satisfies the public lower bound as well.

## Actual [4,16]

Growth would force source head13 and low carry1=1. Its second emission is (p1+1)%10+(13+carry(L-1))%10, which is at most9+4=13. It cannot equal16. Nongrowth therefore gives the SAME actual predecessor prefix [2,8,t/2] at unchanged width W. The first public bound applies at W>=5 and yields 4<=t/2, hence t>=8.

## Scope and provenance

Both public endpoints have seven explicit callers and no third- or fourth-column premise. All predecessor choices come from the supplied canonical actual row. No unrelated predecessor, generic admissibility witness, census, or asserted actual occurrence is used.

Eleven utility bodies are copied literally from the corrected C189 source. The twelfth, growing_two_second, is copied from the separately reviewed high-third source. The accepted Foundation and Actual196OuterOneGlobal modules are the only direct Lean imports. Their proofs are not rerun.

Root suggested the stronger general target and preliminary equations. R134 supplied the held exact scalar helper and qualified the narrower old TwoEightHighThird API. V1's overlap consultation concerned the superseded specific fourth-column route and contributes no proof credit to these general bounds. The complete proof source is Native117-authored.

M193's downstream composition is assigned to V1. This packet neither changes the fixed six-module native scope nor claims native acceptance.
