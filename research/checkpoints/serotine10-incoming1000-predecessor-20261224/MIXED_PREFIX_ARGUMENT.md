# Mixed-carry exclusion of the original prefix (10,8,1)

Status: source/API reviewed, UNCOMPILED. Lean source `MixedPredecessorPrefix.lean.txt`, SHA-256 `00067a389ce984b8df1042246cbba456c014ce6b79c96d079b62b6274d4c95d8`, 9000 bytes, six public endpoints. Researcher25's independent review is `mixed-prefix-review-r25.md/json`. No P196 verdict is asserted.

## Actual target

For every positive ordinary seed `n`, every `t>=2`, 和 every canonical digit representation of `orbit n t`, its symmetric digit-pair word cannot start `(10,8,1)`. Unlike the earlier three-nongrowth classification, this statement places no restriction on either of the preceding terminal carries.

Both forbidden triples have distinct first/third 和 second/third entries. The existing symmetry lemma therefore makes an output with that triple at least five digits wide, so its actual input is at least four digits wide. Every low column 和 reflected carry cut used below is consequently physical, including the third cut.

## First obstruction: (5,4,0) is never an actual positive successor

In the nongrowth case, the first output coefficient 5 forces source outer coefficient 2 和 the first inward high carry 1. The next output 4 then forces source coefficient 12 和 the next high carry 0. The low carry entering column two is 1. A zero third output would require both computed digits to be zero; the zero high carry simultaneously bounds the underlying source sum below ten. The actual carry/emission equations make these conditions inconsistent.

In the growth case, output outer 5 和 terminal carry 1 force source outer coefficient 14. The low carry entering column one is 1. The output coefficient 4 forces source coefficient 9, with both relevant high carries zero. The delayed digit entering the third output is therefore exactly 9. The third output is at least 9, contradicting zero.

`no_output_prefix_five_four_zero` proves both branches on the same admissible full word. `numeric_one_step_no_five_four_zero` transports the result through the existing canonical representation theorem for the same numeric successor.

## Second obstruction: every inverse of (10,8,1) is (5,4,0)

An overflowing output with outer coefficient 10 forces source outer 9, first inward high carry 1, 和 low carry 0. The next output coefficient 8 forces source coefficient 18. Its delayed digit is at least 8; hence the third output cannot equal 1. Thus an actual predecessor of `(10,8,1)` must be nongrowing.

In that nongrowth case the existing exact even inverse lemma, first at output 10 和 then at output 8, forces source coefficients 5 和 4, with both carries into column two zero. Output coefficient 1 forces source coefficient zero. This is the same physical predecessor prefix `(5,4,0)`, already excluded as a positive successor.

## Numeric composition

The two-step theorem takes canonical digits of the actual intermediate number `step n`; it does not choose an arbitrary inverse word. `representation_next` 和 `represented_prefix_iff` identify the output word with the caller's canonical digits for `orbit n 2`. The exact pullback then contradicts the first one-step obstruction. `orbit_add` transports this argument to every actual time `t>=2`.

The last endpoint applies directly to the original incoming-nine classes. Given actual prefix `10,{8,17},{1,10}` at time at least two, it proves that coefficient one equals 17 or coefficient two equals 10. This removes the `(10,8,1)` alternative independently of the earlier clock. It does not eliminate the other three alternatives or prove that all hypothetical first palindromes have this prefix.

Only the original accepted `PrefixObstruction` 和 `LychrelDigitSums` modules are imported. Their exact source/replay-key intake is shared with the preceding six-endpoint generic inequality. No new experiment, unverified pending import, or repeated accepted proof is used.
