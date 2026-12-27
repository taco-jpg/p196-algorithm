# Independent source/API findings: adjacent boundary and M16 five fibre

Status: PASS at source/API review; both new modules remain native pending. This review reads exact source and supplier bytes. It does not execute Lean, a solver, a finite enumeration, an existing proof, or any original evidence operation.

## 1. Public scope and complete cases

The four printed selectors are precisely the four new public theorems. The generic obstruction takes the five normalized observations at the same rotation and time, with the coefficient at column k and four carry observations at k+1. Its spatial premise is origin(t) <= k, not strict interior. Both rotation parities and both equality/interior spatial cases are present. The M16 endpoint preserves the original First228, width, even time, 36 observed rows, values, inlets, low-mode, second-bit and M16-selection assumptions.

## 2. The actual first-cell formula has all checked-transition premises

The formula obtains actual Fields.Laws for horizon t+2 and the checked edge from the same First228 Q. Even time gives growth(t)=1 and origin(t+1)=origin(t). The existing origin-step identity then gives pJL=1. The actual outer lengths agree; width and origin(t)<M give both J and J2 positive. These are exactly the six arguments of FirstCellTransition.checked_first_cell. The latter derives positivity of U itself from the checked edge; no extra omitted outer-band premise is needed.

## 3. First-cell indexing is actual, including equality at the origin

The next coefficient uses J2 at offset origin(t)-origin(t+1)=0. The current coefficient and carries use offset origin(t)-origin(t)=0. Unfolding only the field definitions and lowDigit therefore yields the stated first-cell formula with the actual final U coefficient. The proof does not apply an interior transition at offset zero and does not complement physical laws or U.

## 4. Every quotient law has its required time and space guard

The four generic inlet/high laws are at t and t+1, both strictly below t+2. They use k<M, origin(t)<=k, and origin(t+1)<=k from even-time origin equality. The auxiliary bit bounds at k+1 need only their time guard in the exact Physical API; no unproved k+1<M premise is required. The strict interior column_step is called only after deriving origin(t)+1<=k.

## 5. Even normalization: the present raw carries are forced

In the even rotation branch normalization is the identity. With A=9, upper inlet 0 and the lower inlet bounded by 1, upper inlet=(A+lower inlet)/10 forces lower inlet 0. Upper high 1 then gives lower high=(9+1)/10=1. The next upper inlet 0 gives the next coefficient <=9. These facts use the actual lower and upper ports of the same field.

## 6. Even normalization at the origin is impossible

At k=origin(t), the existing dual first228_boundary_output applies to raw coefficient 9, low 0 and high 1. It returns the actual next coefficient in {11,13,14}, contradicting its <=9 bound. This is the equality case missing from a strict-interior-only seed argument, and all of its width and parity hypotheses are supplied.

## 7. Even normalization in the interior derives the missing next nine

At k>origin(t), column_step and growth 1 give next = 9 + (previous coefficient + 1) mod 10. The residue is nonnegative, while the next upper-inlet law already gives next<=9. Hence next=9. The next lower inlet and high are both 0. The six facts, in exact constructor order, are the accepted dual Seed: values 9/9, lows 0/0, highs 1/0. Only then is the existing dual no-seed theorem applied.

## 8. Odd normalization is inverted with the necessary natural-number bounds

The coefficient equation is 18-A=9, so raw A=9. The three normalized zero-bit equations are inverted using explicit upper-port bounds <=1. A normalized high of 1 is 1-H=1 and directly forces raw H=0. The raw upper-port pattern is therefore lows 1/1 and highs 0/1. No unjustified cancellation of truncated Nat subtraction occurs.

## 9. Odd normalization forces the opposite present raw carries

The current inlet equation, raw A=9 and lower-inlet bound force lower inlet 1. The current high equation gives lower high 0. The next upper inlet 1 and next lower-inlet bound force the next coefficient >=9. The original laws are unchanged; the proof converts only the five observations from normalized to raw coordinates.

## 10. Odd normalization at the origin uses actual outer residues

The new checked first-cell formula with raw value 9, low 1 and high 0 gives next = U_last mod 10. The accepted even_outer_residue says (U_last+1) mod 10 is 2, 4 or 5. In the three cases U_last mod 10 is respectively 1, 3 or 4, contradicting next>=9. This inference works for any natural U_last and requires no new digit-bound or complemented outer-band assumption.

## 11. Odd normalization in the interior derives the other seed

The strict-interior update is next = (9+1) mod 10 + previous mod 10 = previous mod 10 <=9. Together with next>=9 it forces next=9. The next inlet/high are both 1. The exact primal Seed constructor order is values 9/9, lows 1/1, highs 0/1. Its existing no-seed endpoint takes the derived strict margin and the original even time and width.

## 12. The generic obstruction adds no future origin assumption

The only source-time margins are for t and t+1, and even-time origin equality supplies the latter. Both accepted no-seed endpoints take origin(t)+1<=k and do not request origin(t+2). The proof does not infer a first-cell result by extending an interior formula to a missing predecessor.

## 13. The M16 five projection uses the complete same-array profile

DepthTwelveProfile.five_outer supplies A14,12=15, L14,12=0 and A14,13=9. The existing EarlyRows disjunction then forces H14,12=1. The existing OuterFibres disjunction with A15,12=5 forces L15,12=0. All data come from the same p, without replacing its retained Continuation or its earlier profile by a selected witness.

## 14. The two remaining high carries use exact existing APIs

The chain p.original.original is the existing SixteenSuccessorProfile, with A15,11=13 and H15,10=1. The ordinary Boundary.high11 at row15 gives H15,11=1. TwelfthBoundary is that same Boundary on arrays shifted one depth, so its high11 at row15 means H15,12=(A15,12+H15,11)/10. Under the five assumption this is 0. Both row15 bounds are within the API's source rows 0..34.

## 15. The physical attachment preserves the +13 margin exactly

The M16 endpoint reconstructs the same normalized arrays and obtains the prior complete physical profile with the identical Q/rotation/t/c and original observations. It weakens +13 to the eleventh-boundary +12 requirement, while using +13 directly for the twelfth boundary. It then sets the generic obstruction's time to t+14 and column to c-13. The existing margin yields origin(t+14)<=c-13, including equality, and (c-13)+1=c-12. Evenness, width and the next-time identity (t+14)+1=t+15 follow from the stated natural-number premises.

## 16. Conjunction projections and conclusions are exact

The five facts returned by five_adjacent_ports are A14,13=9, L14,12=0, H14,12=1, L15,12=0 and H15,12=0 in that order. The five final arguments project precisely those fields and transport the last two to t+15. The conclusion excludes only A15,12=5 under the original M16 hypotheses. It adds no depth13 recurrence, +14 margin, temporal period, complete M16 exclusion, First228 existence or P196 conclusion. The prior 7/8/9 fibres remain available through the unchanged earlier profile.

## Validation limit

The static checker binds exact inputs, public declarations, audits, guard text, supplier APIs and source paths. These checks complement the mathematical/API review; they do not establish successful elaboration, resource usage or an accepted object. No compiler or proof body was invoked. Native verification remains a separate future action owned by Root.
