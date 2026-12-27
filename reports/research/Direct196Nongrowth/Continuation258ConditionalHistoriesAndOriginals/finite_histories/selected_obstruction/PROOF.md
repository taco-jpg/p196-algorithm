# Fixed conditional18 histories: the missing selected-Q condition

## Result and scope

The eighteen already supplied conditional histories have nine distinct current integers and nine distinct current column words. All eighteen records remain in DATA_OBSERVATIONS.json with their original prefix group, G profile, spatial index, and complete forward states.

For every fixed current word, the future clock is 000100, but its Q word contains no adjacent pair with previous value 9 and current value 10, 11, or 14. Therefore none of these words supports the complete SAME-selected certificate for any start k. This includes selected=E, where E=L-1, and even the extra selected=0 boundary with truncated Nat subtraction.

For each supplied current integer, its seventh reverse-and-add iterate is not a palindrome. The actual13 domain's future-palindrome premise is consequently missing for all eighteen models. This is a finite obstruction to transferring these models into that domain. No supplied model is identified with a state on the orbit of 196.

## Exact retained contract

The admitted actual U13 source is bd1103a2cf680251a80a9d25d3cb4321a17113ab, bound by admission 625d03e776eac85fdb12f93919039e75166d9711. Its original thirteen arguments include a canonical representation of orbit(196,t), the six-column prefix [1,7,15,11,6,14], the future clock 000100, and Palindrome(orbit(196,t+7)).

The later selected branch is guarded by Q5=16, U10=5, and Q11=9, followed by its retained x/r/n history and other branch conditions. In these fixed histories U10=9, Q5 is 14 or 15, and Q11 is never 9. The later branch's width30 and centered x>=13 conditions are also absent at widths25/27. Those are conclusion-side branch requirements, not extra original domain premises.

The complete selected certificate is:
- k <= selected < L;
- Q(selected) is 10, 11, or 14;
- Q(selected-1)=9;
- Q-low(selected)=0 and Q-back(selected-1)=1;
- S-low(selected)=1 and S-back(selected)=0;
- Z-low(selected)=1 and Z-back(selected)=0;
- every Q position from k through selected-1 is 9.

The exact accepted mirrored first-exit source bfc8ca2945d0d0c3140fd27826a94d3e8d70777a retains this entire certificate. Its uniform W-smallness premise is unavailable: every fixed history has an interior W coefficient above 9, despite W0=9 and W overflow0. The report records each first violation.

The Q9 successor values occurring in the supplied words are exactly {0,1,3,5,12,15,18}. This finite set is disjoint from the required exit values {10,11,14}. The Lean selected-certificate proof needs only that necessary edge condition; all remaining certificate fields are retained in its input.

## New Lean source

Module P196.Direct196Nongrowth.ConditionalEighteenSelectedObstruction has three public endpoints:

1. supplied_current_values_fail_seventh_palindrome, full2: each of the nine supplied current integers fails the seventh-step palindrome.
2. actual_seven_before_palindrome_avoids_supplied_values, full2: under the original future-palindrome hypothesis, orbit(196,t) is not any of those nine integers. It uses the exact public LychrelCertificates.orbit_add identity; it asserts no occurrence of a supplied value.
3. supplied_current_words_have_no_selected_certificate, full5: the entire retained certificate is impossible for any of the nine supplied current words and any k/selected.

Only P196.Foundations.LychrelDigitSums is imported. The current integers and words are literal finite data, generated in first-occurrence order from the eighteen supplied histories. Finite membership branches use standard kernel decision; the selected statement keeps the actual nextColumns and carry definitions. No mirrored corridor, scalar table, predecessor search, or actual13 wrapper is re-proved.

ImportedAudit.lean.txt expands all three public types, including the complete selected certificate and both literal lists, and requests all three axiom reports.

## Reproduction and status

CHECK_AND_BUILD.js reads only COMPLETE_INPUTS.json. It verifies the exact dataset, earlier complete numeric report, actual admission/source, mirrored API source, and Foundation pins. From each already supplied current integer it computes exactly seven forward numeric steps. Quotient/remainder reversal is checked against string reversal; every addition is checked against folded carries, emitted digits, widths, and column words. All finite permitted start/selected pairs are checked, without generating a new model or searching for predecessors.

Two actual cloud JavaScript executions produced byte-identical source, audit, metadata, observations, and report. The retained checker history records one pre-freeze whitespace-normalization fix in a source-lookup assertion; no mathematical/source correction arose from it.

This packet is SOURCE_ONLY_UNCOMPILED. There has been no Lean compile, replay, or full audit execution for this new module, and no host/native/ref/provider-original action. The native cost of the finite decisions is unmeasured.

The remaining construction obligation is a compatible complete current/future word satisfying the actual branch guards and the SAME selected certificate, in addition to the older spatial frame. The present result does not exclude other completions, resolve backward J/K ancestry, assert a global no-return theorem, or decide the P196 conjecture.
