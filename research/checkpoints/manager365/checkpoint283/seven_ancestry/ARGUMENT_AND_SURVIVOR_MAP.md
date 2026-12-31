# SAME actual 7/5/15/18: fourth-coordinate incoming restriction

Status: SOURCE_ONLY_UNCOMPILED. No compiler, replay, imported-audit execution, provider replay, host probe, table lookup, seed search, control change, or mathematical admission occurred.

## Selected source result

The new core exposes two actual-clock theorems, each with nine explicit inputs. The first takes a SAME canonical orbit196 row [3,12,17,8] at clock k >= 3. The second takes a SAME canonical row [7,5,15,18] at k >= 4. Width, actual predecessor, output columns, complete digit map, all retained carry cuts, 和 actual earlier-image availability are derived internally.

The source imports only the existing accepted ZeroGapASecondActual 和 PreviousImageCore. The existing canonical_one_sixteen_not_image theorem is applied literally; its proof is not reconstructed. The older canonical_prefix312_preimage/actual_predecessor_grows wrappers require target third4/9/6, so they are not applicable to target third17.

## First actual edge

Write c_i = carry p i 和 beta_i = backCarry p K i at the genuine incoming source width K. The ordinary paired equation is
  q_i + 10(c_(i+1) + beta_i) = 2p_i + c_i + beta_(i+1).
The growing inner equation is
  q_i + 10(c_(i+1) + beta_(i-1)) = p_i + p_(i-1) + c_i + beta_i.
Both are exact Foundation transport equations, not independent free ports.

For target [7,5,15,18], the growing outer equation 和 true reflected outer recurrence force source p0=16,c1=1. At index1 the actual equation becomes
  10c2 = p1 + 2 + beta1,  c2 = floor((p1+1)/10).
The source coefficient bound p1<=18 和 beta1<=1 exclude both c2=0 和 c2=1. This rejects the growing mode before any source witness is substituted.

The nongrowing mode yields the SAME actual source S:
  prefix [3,12,17,8],
  forward cuts (c1,c2,c3,c4) = (0,1,1,0),
  reflected cuts (beta1,beta2,beta3,beta4) = (1,1,0,1),
  width(S) = width(R).
The public result retains Canonical at the actual earlier clock, actual step, SameIncomingDigits, nongrowth 和 every displayed cut.

## Second actual edge: reuse of the existing image obstruction

For SAME S=[3,12,17,8], a nongrowing genuine predecessor would have prefix [1,16,8,4], forward cuts(0,1,0,0), reflected cuts(1,0,0,0). Its first two coefficients invoke accepted canonical_one_sixteen_not_image.

The rejected source is an actual orbit196 word at k-1. The proof derives
  ((k-1)-1)+1 = k-1
from k>=3, then uses its genuine step from orbit196((k-1)-1). No new history input or free predecessor is introduced.

Thus S has a growing predecessor T, width(T)+1=width(S), with source head12/18. The second/third true equations give:
  (T2,cT3,betaT2) = (8,0,0) or (17,1,1).
The retained fourth equation is
  8 + 10(cT4 + betaT2) = T3 + T2 + cT3 + betaT3,
with cT4=floor((T3+cT3)/10) 和 betaT3=floor((T3+betaT4)/10).
It yields exactly these necessary alternatives:

| T prefix | cT1,cT2,cT3,cT4 | betaT1,betaT2,betaT3 | betaT4 |
|---|---|---|---|
| [12,18,8,0] | 1,1,0,0 | 1,0,0 | <=1, not fixed |
| [12,18,17,0] | 1,1,1,0 | 1,1,0 | <=1, not fixed |
| [12,18,17,9] | 1,1,1,1 | 1,1,1 | 1 |

All alternatives are necessary consequences within the actual history predicate. No full-word realization or actual occurrence is asserted for any listed alternative.

## SAME-parent attachment

The selected immutable parent is b23752d057b148349bd10e86d48b57ee52d21da2. Its full source record has SAME W=[5,7,4,...], its actual growing source P, 和 SAME nongrowing source R of P.

The attachment uses only the already retained JointFourteenFourth implication:
  W3=11 -> P2=11 -> R=[7,5,15,18], betaR4=1.
The new theorem destructs that existing witness record, calls the actual incoming theorem on the very same R, then reconstructs the complete original record with its guarded refinement. No replacement R, P, W, original a/H, source digit map, or caller selector is chosen.

The generic SAME-W bridge has explicit k>=6. The higher bridge has no extra clock parameter: its existing 100<=k-4 field derives the required room. Original13 remains the unchanged a684 source with its original13 inputs, original selector, E1=0 condition, actual witnesses 和 parent results. No new full13 wrapper or weakened replacement was authored.

## Survivor map back to Original13

Use original a/H=[2,12,9,...] at t-6; c=[1,6,4,...] at t-7; v=[10,14,9,...] at t-8; W=[5,7,4,...] at t-9. These names denote the SAME retained records.

The following is direct substitution into OneSixFourIncomingPorts, TenFourteenNineIncomingPorts 和 FiveSevenFourIncomingPorts. The old fourth obstruction already removes W3=14. No table search is used.

| original a3 | c3 | beta_c4 | v3 | W3 | beta_W4 | Current consequence |
|---|---|---|---|---|---|---|
| 4 | 12 | 0 | 2 | 11 | 0 | New restriction only if SAME P2=11 |
| 5 | 12 | 1 | 2 | 11 | 0 | New restriction only if SAME P2=11 |
| 6 | 13 | 0 | 3 | 11 | 1 | New restriction only if SAME P2=11 |
| 9 | 9 | 1 | 9 | 9 | 1 | Outside the new guard; retained |
| 9 | 14 | 1 | 4 | 12 | 0 | Existing joint theorem forces P2=2; retained |

For the first three rows, P2=2 remains outside the new guard. For a3=9, both retained subarms remain. E1=1 remains wholly outside this E1=0 composition.

No initial a3=4/5/6/9 case, 和 no entire original five-case B/G/E row, is removed by this increment. Only two predecessor modes are excluded: growth into R=[7,5,15,18], 和 nongrowth into S=[3,12,17,8]. Their replacements leave the three T alternatives above.

Original clock alignment:
  a:t-6, c:t-7, v:t-8, W:t-9, P:t-10,
  R:t-11, S:t-12, T:t-13.
The original t>=110 condition supplies all positive clocks. The public raw proof itself uses only its weaker displayed hk assumptions.

## Precise remaining obstruction

The new fourth-coordinate alternatives are not contradictory. The unused cross-row information nearest to them is the retained betaR4=1 in the SAME parent. It must be combined with the actual next column, rather than another predecessor prefix.

At index4, the first required joint system is:
  S4 + 10(cT5 + betaT3) = T4 + T3 + cT4 + betaT4,
  R4 + 10(cS5 + 1) = 2*S4 + betaS5,
  1 = floor((S4 + betaS5)/10),
  1 = floor((R4 + betaR5)/10).
The first equation uses the three T alternatives; the second uses cS4=0,betaS4=1. The last equation is the original parent's betaR4=1. All bits must remain tied to their real symmetric widths.

To connect further toward the original a3 rows, the exact retained maps also require:
  P4 + 10(cR5 + 1) = 2*R4 + 1 + betaR5,
  W4 + 10(cP5 + 1) = P4 + 19 + betaP4.
Here cR4=1 is derived from R3=18,cR3=1, 和 P3=18,cP4=1,betaP3=1 are in the old guard. These equations are identified as the next unformalized join, not a claimed exclusion or an additional caller assumption.

A future application at index4 must derive room from the same actual clocks. In Original13, T is at t-13>=97; numeric196_width_bounds plus canonical width uniqueness supplies room without adding a width premise. The current new source does not assume or claim this next-column result.

## Audit 和 status

Core full6/28; bridge full4/15; combined full10/43.
All six public definitions are bound by full-body Iff.rfl examples. All four public theorem audits reproduce the complete types 和 every ordered argument, then call the fully qualified public theorem directly. All10 axiom queries are present; no query output is fabricated.

Source-only status includes elaboration, tactic cost, resulting axioms 和 dependency compilation. Existing accepted suppliers retain their original status; pending parent modules remain pending. All old sources are immutable. No actual196/global contradiction or branch admission follows from this packet.
