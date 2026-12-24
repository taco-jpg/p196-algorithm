# Count decomposition candidate

Status: separate uncompiled source candidate. The active Count source 和 compiled
object remain unchanged. No compiler, checker, or graph computation was executed
while preparing this candidate.

## Actual observed failure

Count attempt02 compiled successfully in111.925377669seconds. Its object has461144
bytes 和 SHA256 `c96b365f6459369f4a37fb8348922ef0fff3dab807a28c1c50d7a15dd78b45f8`.
The official replay terminated with returncode-9 after53.293507359seconds; its log
is empty 和 no imported audit followed. No declaration-level timing is present.
The failure’s exact location 和 cause remain unknown.

The complete attempt02 files 和 exact object are retained in `baseline/attempt02`.
Earlier failure evidence remains in its original location.

## Source assessment

The monolithic source finishes its row 和 total proofs with `omega` while the
expressions still contain closed `countPair` or `countRow` applications. Such
terms offer a plausible source of expensive definitional normalization. This is
a source-level hypothesis, not an established diagnosis of the termination.

The candidate splits the proof into six modules: algebra, each of the two new
pair filters, each changed row, 和 final assembly. The algebra keeps the repaired
pointwise predicate equality. The two19-element filters retain their exact
existing new statements.

For the changed rows,36 unaffected pair values are obtained from the original
accepted private pair theorems via equality transport. Row assembly rewrites
every entry to its known literal before finishing. Final assembly similarly uses
17 unchanged old row theorems, the two new row results, 和 the original1005 total.
The arithmetic after rewriting contains literals only. Final cancellation uses
`Nat.add_right_cancel`; no `omega` is applied to concrete count expressions.

The original two definitions 和 seven public theorem headers are byte-identical.
Their defining modules change under this proposed decomposition; registry
endpoint mappings must follow the new modules if the parent promotes it.

## Execution order after review

1. `TransparentFourthSccCountAlgebra`
2. `TransparentFourthSccCountPair49`
3. `TransparentFourthSccCountPair108`
4. `TransparentFourthSccCountRow4`
5. `TransparentFourthSccCountRow10`
6. `TransparentFourthSccCount`

Only the parent may promote or execute this candidate. No performance benefit or
new kernel acceptance is claimed from source review alone.
