# Upper carry-chain obstruction and the H9 following restriction

Status: source/API reviewed; native execution pending. The selected raw module imports only Lean and the original accepted AZeroUpperBalanceConservation. The H9 consumer is a separate pending composition and is not part of the proposed next18 raw-only addition.

## General upper obstruction

Assume a growing P state with balance B≤6, bounded but free low/high carry bits, L01, K11, and J.high=1. The supplied ordinary transitions cover rows1–4 and emissions cover rows1–3. The J quotient equation and its next high bit bound give a4≥9. The K quotient and low equations force its next low bit to1; the accepted nongrowing conservation identity then yields a3≥14. At L, the quotient equation and the K lower bound exclude a2=9, so the next L low bit is1. Conservation at L yields a2≥17. In contrast, P balance implies delay≤B+1; the emission digit is≤9, hence a2≤B+10≤16. These bounds contradict. This uses no H input, lower profile, F bit, binary terminal input, fit condition, width relation, or original-history witness.

The accepted scalar is reused by its complete seven-input type through Lean.mkPrivateNameCore; no accepted scalar proof is repeated. UpperGrowingBalance and UpperNongrowingCut are transparent definitions identical to the corresponding ZBalance/ZNG bodies.

## Exact H9 refinement

The existing five-case classifier is called once. Its complete return, including the original crossed profile, all five cases and both P carry/input correlations, remains the first conjunct. The P5/L01/K11/J01 arm is impossible by the general bound at B=5. The P7/L00/K10 arm is also impossible with a following upper column: K.high=0 bounds K input by9; L00 conservation bounds L input by4, while the P7 balance and its bounded low bit force delay≥6 and therefore P emission≥6. This contradiction uses no following H restriction.

The remaining alternatives are exactly the parent P8 neutral arm, the P3 arm, and the P6 arm, with their complete original input vectors and cuts. Their disjunction is a necessary restriction, not a claim that any arm has an actual original-history realization or that a neutral recurrence closes. Free P bits and correlations remain in the retained parent return. The author makes no native or canonical acceptance claim.

## Version history

Historical consumer ed9984a9 contains the initial P5-specific argument. Selected consumer e00effb4 adds the lower-independent general import and replaces only that P5 private body with the B=5 application. The two exact spans invert literally; the public type, P7 proof, full audit and every other old byte remain unchanged. The raw cede1b00 module is new. Both selected full11 audits print the fully qualified endpoint axioms.
