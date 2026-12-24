# Exact nonfull B family: unverified source argument

The complete Lean candidates are `BDeltaOneFullWord.lean` and
`BDeltaOneExactValue.lean`. No compilation, checker replay, or imported
axiom audit has run. The accepted `ZeroGapBValue.source_value` and
`target_value` are reused unchanged; no full-B formula is reproved.

Write `r=m+4`, `L=2r+1`, `S=[5,15]++9^m++[15,5]`, and
`B=[11,11]++0^m++[11,11]`, where the powers here denote repeated lists.

At positive actual196 time `t`, the given canonical current word has width
`L=2m+9`, prefix `B`, carry1, and a palindrome at `t+1`. The accepted
overflow criterion makes every coefficient0 or11. Its odd-width centre
is even, so the current centre is0.

Accepted `previous_B_prefix` recovers the SAME canonical predecessor at
`t-1`, at width `L`, with carry0 and prefix `S`. `representation_next` and
canonical uniqueness identify its entire successor with the current row.

The source low carry is0 after5,1 after15, stays1 across the nine-run, and
is1 before the final5 and0 after it. The nine-run step consumes accepted
`IncomingCarry.carryIn_nines` and `carryIn_actual_interval`.

The last prefix emission is
`11=6+(5+carry q (L-r))%10`. The inner carry is at most1, hence it is0.
The public `source_shell_boundaries` endpoint therefore gives both
`carry q r=0` and `carry q (L-r)=0` for EVERY `L>=2m+9`. It leaves the
middle word unrestricted and makes no canonical-middle claim.

At exact width `2r+1`, put `c=q r`. The zero current centre gives
`0=2*(c%10)`, while the recovered carry after that centre gives `c/10=0`.
Thus `c=0`, excluding10 using the SAME actual carry. Symmetry then proves
the complete source is `S++[0]++S` and the current word is `B++[0]++B`.

For a list `w`, positional concatenation gives
`wordValue(w++[0]++w)=wordValue(w)*(10^(length w+1)+1)`.
Applying the two accepted block-value formulas and `step_eq_word_value`
at the original times proves the proposed pair:

```text
orbit 196 t     = (66*10^(m+2)+55)*(10^(m+5)+1)
orbit 196 (t+1) = 121*(10^(m+2)+1)*(10^(m+5)+1).
```

`actual196_delta_one_full_words` additionally retains the actual canonical
predecessor, its prefix, its complete word, and every successor coefficient.
The main value endpoint requires only `0<t` and `m:Nat`; no first-hit or
`m>=4` premise is used. It does not exclude membership in this family and
does not resolve P196.

Earlier sources are preserved as `BDeltaOneFullWord.initial.lean.txt` and
`BDeltaOneFullWord.explicit_run.lean.txt`; the latter's exact receipt is also
retained. Current identities and all read accepted dependencies are in
`BDeltaOneExactValue_source_receipt.json`.
