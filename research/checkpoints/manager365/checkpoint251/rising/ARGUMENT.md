# Every genuine rising edge before the SAME exit

Status: SOURCE_ONLY_UNCOMPILED. No Lean, PREPARE, native stage, provider replay, host probe, certificate enumeration, or finite transition search was performed for this increment.

## Exact conclusion

The original anchor q remains a witness of ReignitionRefinement. Under the same admissible S, nongrowing S -> P map, FourStepRows, FirstHighCut, 和 retained A-nine band, the new public theorem states:

    forall a, q <= a -> a < r ->
      carry S a = 0 -> carry S (a + 1) = 1 ->
      SourcePulseAlternative S P K r a

The conclusion is exactly the existing definition:

    r <= a + 5
    or exists d,
      d <= a + 5 and d < r and SourcePulseReturnAt S P K a d.

The returned d is after a, carry S is one from a+1 through d, carry S(d+1) is zero, S d <= 4, reflected S at d is zero, 和 P d is the original exact image 2*S d + 1 + backCarry S K(d+1). No later a is named FirstSourceReignition. No post-return zero band, bound on the number of pulses, order conclusion m <= j, global word realization, or actual196 claim is added.

## Genuine preceding-image restriction

At a genuine rising edge, the existing LowImagePorts disjunction leaves only the source-high arm. The small-source arm has next carry zero. Every source-nine arm either has next carry zero or current carry one. Therefore:

    10 <= S a <= 14
    backCarry S K a = 1
    backCarry S K(a+1) <= 1
    P a + 20 = 2*S a + backCarry S K(a+1).

The preceding LowImagePorts is used at a-1, with the actual identities carry S a=0 和 backCarry S K a=1. Its surviving cases are:

- S(a-1) <= 4, with P(a-1) = 2*S(a-1) + carry S(a-1) + 1;
- the source-nine orientation with P(a-1)=9.

Both yield P(a-1)>0. This does not establish that P(a-1) is odd: the current carry at a-1 may be one after a previous pulse. The proof makes no such oddness assertion.

## SAME prefix transport 和 previous Q

The existing private prefix_transport remains in ReturnCore. It is called once, from the original q to a. The function body 和 its induction are unchanged. The required A-nine band is used only below j; q <= a < r <= j. No A-nine assertion after the departure is introduced.

The Q-even fact is already a field of the original ReignitionRefinement. The true UpperEdge at a-1, including the bound on its next reflected P bit, gives backCarry P K a=0. The existing public zero_back_predecessor then gives

    Q(a-1) = 2*P(a-1).

The transported PrefixInvariant, Y's actual zero/one ports at a, 和 reflected P zero leave previous Q in {0,4,14,18}. The positive image just proved excludes only zero. Values 4,14,18 remain. The new ReignitionCore wrapper performs this exact elimination before calling the unchanged private nine_reignition_rows.

## The four exact starting rows

Every later rising edge strictly before r therefore satisfies the original ReignitionBeforeRows, including all correlated carry fields in its unchanged definition:

| Q(a-1) | S a | P a | Q a | Z a | reflected S(a+1) |
| --- | --- | --- | --- | --- | --- |
| 4 | 10 | 0 | 0 | 4 | 0 |
| 14 | 14 | 9 | 18 | 14 | 1 |
| 18 | 10 | 0 | 0 | 9 | 0 |
| 18 | 13 | 7 | 14 | 14 | 1 |

The previous-Q4 row is retained. It covers the possibility highlighted by the earlier local return-then-reignition pattern. The table is a projection only; the Lean result returns the entire original predicate, including both Z-port orientations of the third row. No table row is advertised as a complete symmetric word.

## Reusing the bounded pulse obstruction

PulseCore gains pulse_returns_of_before_rows, a generic theorem with the explicit starting row, carry-one start, actual UpperEdge rows, LowImagePorts, reflected-P-zero ports, 和 bounded source carries. Its proof calls the existing private first_fall_or_on 和 five_cell_obstruction. Neither private proof is modified or reconstructed.

If r <= a+5, the first disjunct is immediate. Otherwise a+6 <= r. The true source carry is bounded on a+1 through a+6. If it stays one throughout, the unchanged five-cell obstruction rejects the four allowed starting rows. Otherwise the first drop supplies d in [a+1,a+5]. The unchanged source_one_return_ports supplies the exact source/image fields at d.

ReturnCore derives every premise of this generic theorem from the original source/row/anchor context. Y i=9 is used only for a <= i < r. Reflected P zero is derived up to i=r using Q(i-1) even, which is available because i-1<r. Every physical column argument is below m<K. The true widths remain S/P/Q at K 和 Z/Y/A at K+1.

## Dependency direction 和 unchanged interfaces

The selected import direction remains ReturnCore -> PulseCore -> ReignitionCore.

ReignitionCore gains one public wrapper for its existing private row classification. PulseCore gains one explicit row/carry theorem. ReturnCore gains two public theorems 和 three small private scalar/actual-row helpers.

There is no reverse import from PulseCore to ReturnCore, no copied prefix induction, 和 no direct use of the private certificateCut representation. All three old complete source bodies are recoverable by removing one exact insertion per module. Existing declarations, proofs, queries, imports, options, definitions, original29 attachments, 和 caller headers remain literal.

## Audit 和 verification scope

The per-module full imported audits have 12/134, 5/49, 和 9/112 examples/explicit outer arguments. The combined full audit has 26 examples, 295 explicit outer arguments, 和 26 ordered axiom queries. The increment-only audit has 4 examples, 75 outer arguments, 和 4 queries. The universal later-a quantifiers 和 all four edge premises are retained inside the final theorem conclusion.

The retained examples are literal prefixes of the corresponding expanded audit files. The audit has not executed; no axiom set is reported as observed. Independent reviews of the prior SAME-q bridge 和 corrected pulse remain prior evidence. The old return-transition review is a separate assignment. New author checks are limited to the additive inverse, interface/call arguments, import direction, original records, 和 full audit coverage.

Native verification 和 independent source review remain required before admission. The substantive new restriction is a bounded length for each genuine source-carry pulse before the SAME exit; repeated pulses 和 arbitrary later zero-carry intervals remain possible.
