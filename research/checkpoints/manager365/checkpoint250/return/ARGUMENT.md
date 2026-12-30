# Actual source return and successor law

Status: SOURCE_ONLY_UNCOMPILED. No host probe, Lean invocation, PREPARE, native stage, provider build/replay, 64-state closure regeneration, or 10,240-case projection was performed.

## New public statements

carry_return_transition uses the original SAME reignition anchor q, ReignitionRefinement at q, the inherited actual rows, FirstHighCut, admissible nongrowing S-to-P map, and A-nine band before j. At any d with q < d < r, the only new event conditions are the actual carry values carry S d = 1 and carry S(d+1) = 0. It returns SourceReturnTransition. It does not require continuous carry one from q to d.

first_return_transition is the full-premise wrapper for the existing SourcePulseReturnAt. That predicate supplies q < d, the interval of carry-one values through d, and the true drop at d+1. Its original fields are unchanged. In particular the wrapper derives carry S d = 1 from the supplied interval; it does not infer it from a local scalar row.

SourceReturnTransition retains the exact current return alternatives. If d+1 < r, it additionally gives ReturnSuccessorRows and both equivalences:

    carry S(d+2) = 1 iff S d = 0
    carry S(d+2) = 0 iff S d = 3 or S d = 4.

No large-Z condition is used by either raw theorem. The existing q=4 boundary is retained: d must satisfy q < d < r, so the result asserts nothing about a nonexistent return before an r=q=4 exit.

## True widths and shared indices

S, P and Q have width K. Z, Y and A retain width K+1 from the actual FourStepRows; no width surrogate is introduced. The reflected source port is backCarry S K i. Prefix cuts use Q(i-1), carry P(K-i), carry Q i, carry Q(K-i), carry Z i, carry Z(K+1-i), carry Y i, carry Y(K+1-i).

ReignitionRefinement supplies r <= j, r < m, the earliest-Y-high cut, Q-even at every i < r, and PrefixInvariant at the SAME q. The prefix is transported to d using only prefix_invariant_step and actual A-nine edges. Each transport edge is strictly before j. The source carry is unrestricted during this transport; an intervening return or reignition does not invalidate it.

The even Q(i-1) balance and the bounded reflected P bit force backCarry P K i = 0 through i <= r. The earliest-Y-high premise supplies Y i = 9 before r and its Y carry ports0/1. Thus the proof never assumes A(j+1)=9 or a post-departure nine band.

## Exact return rows

Write Phi_i = (Q(i-1), carry Q i, carry Z i, backCarry Z (K+1) i).
At the true return, the existing source_one_return_ports gives S d <= 4, backCarry S K d = 0 and
P d = 2*S d + 1 + backCarry S K(d+1).
The public Y01Shape classification of the existing prefix certificate, together with the actual UpperEdge, leaves exactly the following alternatives for the displayed coordinates.

| Case | (S_d,P_d,Q_d,Z_d) | back S(d+1) | Phi_d | Phi_(d+1) |
|---|---|---|---|---|
| R0 | (0,2,4,4) | 1 | (0,0,1,0), reflected Q_d=0 | (4,0,0,0) |
| R3 | (3,7,14,14) | 0 | (18,1,0,1), reflected Q_d=1 | (14,1,1,1) |
| R4a | (4,9,18,9) | 0 | (0,0,1,0) or (0,0,0,1), reflected Q_d=1 | respectively (18,1,1,0) or (18,1,0,1) |
| R4b | (4,9,18,14) | 0 | (14,1,1,1), reflected Q_d=1 | (18,1,1,0) |

Both current and next reflected P bits are zero, and both Y port pairs are0/1. The target reflected Q bit is not arbitrarily fixed. The exact proposition ReturnRowCases retains the correlations above; this table does not assert a full-word realization.

## Successor while d+1 < r

Apply the actual Y-nine UpperEdge at d+1, then LowImagePorts with its true carry-zero input. No continuous new zero band is assumed.

| Return case | (S_(d+1),P_(d+1),Q_(d+1),Z_(d+1)) | carry S(d+2) | back S(d+2) | Phi_(d+2) |
|---|---|---|---|---|
| R0 | (10,0,0,4) | 1 | 0 | (0,0,0,1) |
| R3 | (4,9,18,14) | 0 | 1 | (18,1,1,0) |
| R4a left or R4b | (0,0,0,9) | 0 | 0 | (0,0,1,0) |
| R4a right, zero alternative | (0,0,0,9) | 0 | 0 | (0,0,0,1) |
| R4a right, three alternative | (3,7,14,14) | 0 | 1 | (14,1,1,1) |

R0 forces immediate source reignition at the next column. R3/R4 give one further zero carry only. Their later source values and any later reignition remain open.

The proof uses symbolic constant-divisor arithmetic on the existing row equations and existing Y01Shape cases. It does not recompute the finite prefix closure.

## What is reusable across repeated pulses

The generic theorem keeps the original q as a prefix anchor. It may be applied again at another genuine one-to-zero event d' with q < d' < r, even if source carry was zero at an earlier return. It does not call the later rising edge a new FirstSourceReignition: that would contradict the original definition's minimality from column4.

This is a reusable return-event law, not a globally invariant zero state, a proof that repeated pulses occur, a bound on their number, or an order contradiction. Any proposed renewed-zero-band proof must additionally exclude R0 by a genuine global argument.

## Fixed local counterpattern

The public local_return_then_reignition uses three explicit PrefixCut tuples with fixed witnesses0,2,13 in the existing PrefixInvariant:
s = (sourceLow1,sourceBack0,prefix0),
t = (sourceLow0,sourceBack1,prefix2),
u = (sourceLow1,sourceBack0,prefix13).
Its exact edges are EarlierEdge s t 0 2 4 4 9 and EarlierEdge t u 10 0 0 4 9.

These are two fixed necessary-equation checks expressed in Lean source, not an executed search or closure recomputation. The proof refers to public PrefixInvariant with fixed witnesses and literal cuts; it does not name the imported private certificateCut definition. It demonstrates local carry1 ->0 ->1 consistency. It supplies no finite symmetric Admissible S, canonical digit sequence, first-return history from the original q, complete original29 instance, or actual196 orbit. It therefore does not refute original29 or establish actual repeated-pulse realizability.

## Original29 attachment

The new actual module keeps the entire corrected SourcePulseActual parent as its left conjunct. All29 input parameters and the complete parent conclusion are literal. The SAME canonical t-11 source u, J=K width equation, r and q are reused. The A-nine premise is extracted from the existing RetainedDepartureAt field; no new caller hypothesis is added.

The added universal clause covers every actual one-to-zero event between that q and r. The inherited actual attachment remains conditional on its original Z_r >=16 branch. Root's separate small-Z composition is not duplicated; the new raw law has no such restriction.

## Remaining scope

All new source is uncompiled and has no native admission or observed axiom report. The full imported audits contain every definition body and theorem argument. Adjacent d+1=r behavior, global realization, later source-high exits S12/S14, final_low, original history, and m<=j are not closed by this result.
