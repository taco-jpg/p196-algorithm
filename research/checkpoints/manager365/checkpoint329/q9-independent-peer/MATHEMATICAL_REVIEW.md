# Independent Q9 departure review

**Decision: PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED.** The selected source is a21b445d2f477c6c1cb1427104c43940441ccd92. No candidate source or audit correction is requested.

The new result is a conditional restriction on the already supplied uniform phase walk: if a departure column s = i + 2 * count has Q(s) = 9, the preceding middle column must have Q(s-1) = 8, the departure has H/P/G = 17/14/9, 和 the next column has Q/H/P/G = 0/9/9/0. The existing low-exit index j is therefore s+1. It is not a proof that a Q9 departure cannot occur.

## Exact selection 和 reused authority

| Item | Immutable Git blob |
|---|---|
| Selected source | a21b445d2f477c6c1cb1427104c43940441ccd92 |
| Public 7/86/4 audit | e111d49d2adcddf68d00cc73f863f404177caca0 |
| Full 308/2570/171 audit | 4607604b08219585d5bf4b622778bfc1382c1ac5 |
| Author complete | 32f3da2e94c5d2eb2d2095b874f334dddd0ae8b9 |
| Author receipt | 5b333b040bf3c2664a404ddf10782193b2d3bba5 |
| Exact additive inverse | 4032c3c1f3276875b23e7010a5f1fc245defd754 |
| Full API | 9d47c1c9311fb357f5391c238ca58b5e48b79dc1 |
| SAME supply | 662ec89415fefa9b2849265e258996d8da6851de |

The sole direct import is the selected uniform source 3adebf78f8b607654fe9d502e7ec8150b0519888, with unchanged full audit a469dfb7d39ad74e3ae23e5e9228b979db68bb8b. Its independent decision 78a9cfa11e294bbc53e87be3ab63612870c143d3, complete cec1211a96992db8ed59f9af0a30b93bcbe38856 和 receipt 1bddb3b28ce6a67ca75a109558f8bbe0934ad0f2 are reused. The selected long-phase 75ed7977 和 direct donor d1e621f8 remain exact source-only dependencies. This review does not repeat the parent's four-phase transport proof.

All 14 literal author members 和 all 25 declared author inputs were read 和 authenticated. The review also binds the exact Foundation owner 和 its carry/transition contracts. Historical body-owner pins, including d693, are evidence for the unchanged definitions; they do not assert that a historical full proof body is the latest executable selection.

## The physical equations

Write alpha_X(t) = carry X t 和 beta_X(t) = carry X (width_X-t). These names are explanatory notation only. The actual Lean statements retain the literal carry applications.

The nongrowing cell uses both true quotient equations 和 the full emitted-column equation:

    lo = (x+l)/10
    h  = (x+bi)/10
    y + 10*(lo+h) = 2*x+l+bi.

The growing cell at s uses the previous source coefficient 和 the *outer* reflected inlet:

    lo = (x+l)/10
    b  = (x+bi)/10
    y + 10*(lo+outer) = x+previous+l+b.

Here outer is carry q (W-(s-1)), b is carry q (W-s), 和 bi is carry q (W-(s+1)). Interchanging outer 和 b would change the physical map. The selected source keeps these three cuts distinct 和 obtains them from the same complete admissible word.

Both private extractors are literal copies of the selected parent. They use the Foundation carry bounds, symmetry, reflected carry recurrence, 和 exact growing/nongrowing map. The growing interior identity is invoked only with positive s 和 s<W. The index equality W-s+1 = W-(s-1) is justified under that scope.

## Why Q9 forces the stated departure ports

The last middle state supplies precisely two correlated previous-Q modes:

- previous Q = 8, current ordinary inlet = 0, outer reflected inlet = 0;
- previous Q = 17, current ordinary inlet = 1, outer reflected inlet = 1.

The H 和 P maps at the departure both have ordinary inlet 0 和 reflected inlet 1. These are genuine inherited cuts, not independently selected binary values.

In the previous-17 mode, the Q ordinary output is 1. Its growing equation gives H = 7 + beta_Q(s), hence H<=8. But H's reflected inlet 1 requires (H+inner_H)/10 = 1, with inner_H<=1. That requires H>=9. This mode is impossible.

In the previous-8 mode, Q's ordinary output is 0 和 H = 17 + beta_Q(s). Thus H>=17 和 H's ordinary output is 1. The H cell gives P>=14, so P's ordinary output is also 1. The P cell gives G>=8.

The original full SourceGuard is used through nine_band_step on the preceding NineBandAt. Its conclusion is G=9 or G<=4 at the departure, with the corresponding full state. G>=8 therefore selects G=9. The P equation now gives P=14 和 its inner reflected cut 1. The H equation gives H=17 和 its inner reflected cut 0. The Q equation gives its current reflected cut 0, 和 the quotient for source coefficient 9 then gives its inner reflected cut 0.

The complete selected departure is:

| Quantity | Value |
|---|---|
| Q(s-1), Q(s) | 8, 9 |
| H(s), P(s), G(s) | 17, 14, 9 |
| alpha_Q(s), beta_Q(s-1) | 0, 0 |
| alpha_Q(s+1), beta_Q(s), beta_Q(s+1) | 0, 0, 0 |
| alpha_H(s+1), beta_H(s+1) | 1, 0 |
| alpha_P(s+1), beta_P(s+1) | 1, 1 |

The proof retains the full GrowingCoupledNineAt, obtained from the same NineBandAt alternative. Scalar G=9 alone is not substituted for that full predicate.

## Why the next column is exactly 0/9/9/0

At s+1, the growing Q cell has previous coefficient 9, ordinary inlet 0 和 outer reflected inlet 0. The outer reflected inlet is the already proved beta_Q(s), rather than a freely chosen bit.

The H reflected inlet is 0, so the true quotient gives H(s+1)<=9. The Q source coefficient x falls into three exhaustive arithmetic regions:

- If x<=8, both Q quotients are 0, so H=x+9. The H bound forces x=0.
- If x=9, H is 18 or 19, contradicting H<=9.
- If x>=10, the source bound x<=18 和 binary inner cut make both Q quotients 1, so H=x>=10, also impossible.

Therefore Q(s+1)=0 和 H(s+1)=9. The H quotient then fixes its ordinary/inner outputs to 1/0 和 yields P(s+1)=9. The P quotient fixes ordinary/inner outputs to 1/1 和 yields G(s+1)=0.

The complete following ports are:

| Quantity | Value |
|---|---|
| Q(s+1), H(s+1), P(s+1), G(s+1) | 0, 9, 9, 0 |
| alpha_Q(s+2), beta_Q(s+1) | 0, 0 |
| alpha_H(s+2), beta_H(s+2) | 1, 0 |
| alpha_P(s+2), beta_P(s+2) | 1, 1 |

No value is asserted for beta_Q(s+2). The full context continues to constrain it.

The proof next obtains the full NineLowExit from the original guarded transition, followed by the existing coupled 和 growing low-exit suppliers. It preserves the entire correlated zero-exit record, rather than retaining only G=0.

## Room is proved before the second map

For positive count, let s=i+2*count. The existing walk supplies its last middle at i+2*(count-1)+1=s-1. Positivity justifies this Nat-subtraction identity.

The original bounds s<=j<W give s<W before the departure growing map. Once G(s)=9 is proved, the supplied exit's G(j)<=4 excludes s=j. Thus s<j, so s+1<=j<W. This is established before the following growing map is called.

After the next-column proof gives G(s+1)=0, suppose the existing exit were later than s+1. The same original before predicate would give GrowingCoupledNineAt at s+1, hence G(s+1)=9. The contradiction proves j=s+1.

No new exit, least index or return witness is selected. The already supplied j remains the conclusion's index. The restriction is universal in any positive count satisfying the original walk 和 departure antecedents; its two conclusions remain under that same quantifier.

## Endpoint 和 parent preservation

The raw existing-exit theorem takes 13 inputs 和 returns the complete TenPhaseExitData first, followed by NineDepartureRestriction. The generic enrichment keeps all 24 original parent binders 和 calls the parent theorem once.

The branch endpoint keeps all 17 original binders:

    L W P J a r u v q h p g b c e f old

Its first conjunct is the literal full result of seventeen_fifteen_variable_transport. That retains the complete old history, the q6=8 consequence, the q6=17/A6=6 consequence, the q6=17/A6=15 long-phase result, 和 the existing variable-phase result.

Only the appended consequence is guarded by q6=17 和 A6=15. Inside it, k>=6, the original exit at 3+k, the full before record, 和 Q7=10 remain explicit. The existing center bound 3+k<=W/2 establishes 3+k<W internally. No new width, absolute age, caller guard or independent carry premise is introduced.

The route old.1.1.1 -> EightEntrySystem -> system.2.2.1 is checked against the exact OlderData, CarryData 和 System bodies. It recovers the same q/h/p/g context 和 all complete physical maps.

At the specialized start i=7, the equality j=s+1 implies k=5+2*count when Q9 departure occurs. It supplies no constant upper bound on count or k.

## Audit 和 inverse coverage

The public audit contains seven complete assertions, 86 ordered arguments 和 four full predicate body equalities, with seven matching qualified axiom queries. The full audit preserves every one of the 301 original assertion blocks 和 queries literally, then appends the seven new assertions.

The full 308/2570/171 inventory counts 170 rfl body assertions plus the retained SameIncomingDigits structure-body constructor assertion. The historical author count corrections remain visible.

Every new assertion opens its own namespace 和 the required provider namespaces before use. The recursive carry assertion uses DecimalDigits.carry consistently. Existing let-bearing body assertions remain byte-identical to the already reviewed parent.

The source 和 public-audit inverses recover their empty preimages. The full-audit prefix/suffix inverse recovers a469 exactly. All five copied private declarations remain literal donor copies.

Independent DATA checks pass 1434/1434. The author's saved checker was executed over its exact inputs 和 helpers; its 1057/1057 report reproduces byte for byte. The sole initial independent failed comparison was an observer schema assumption: the author represents failed checks as an array, not a scalar count. That observation 和 its narrow checker correction are preserved. No candidate bytes changed.

## Scope 和 remaining work

This source proves that a Q9 departure is the last interior departure immediately before the supplied low exit. It removes continued traversal after that Q9 column. It does not remove the Q9 history itself, prove complete-word realizability, establish actual196 occurrence, or close the whole A6=15 branch.

The parent interior departures Q in {1,6,15,18}, its separate endpoint alternative, 和 other retained long-phase families remain unresolved by this theorem. There is no uniform exit bound.

The earlier decomposition record's pending/formalization labels are preserved historical observations; the current selected theorem 和 dependency API provide the operative result. No whole-import-cone readiness claim is made. Lean compilation, axiom-output execution, native replay, provider replay, ref mutation 和 numerical enumeration were all absent from this review.
