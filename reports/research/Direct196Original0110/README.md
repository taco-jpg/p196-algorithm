# Accepted original-source0110 criterion

P196 remains unresolved. This cohort establishes an exact conditional source-language criterion 和 a different-seed control. It supplies no all-time avoidance claim.

## Exact criterion

For the supplied canonical representation of n by paired-column word r of width L, `Direct196Nongrowth.canonical_nongrowth_two_overflows_fourth_palindrome_iff_original` states:

```lean
(carry r L = 0 ∧
 carry (nextColumns r L) L = 1 ∧
 carry (nextColumns (nextColumns r L) L) (L + 1) = 1 ∧
 Palindrome (orbit n 4)) ↔ Original0110Grammar r L
```

`Direct196Nongrowth.actual196_nongrowth_two_overflows_fourth_palindrome_iff_original` specializes this to the actual original row at time t 和 ordinary target `orbit 196 (t+4)`. The grammar contains original scalar emissions 和 complete maximal-run witnesses; its definition contains no successor operator or independently selected intermediate word.

`Direct196Nongrowth.original_nongrowth_nine_run_iff` binds all four physical reset cuts 和 both exterior maximality guards, covering endpoint intervals, singletons, 和 reflection overlap. It consumes existing N152 inverse route/port results directly.

`Direct196Nongrowth.original0110_modular_first_hit_control` certifies the full trace

```text
464090 → 554554 → 1010009 → 10010110 → 11111111
```

with its first three literal paired words, carry clock `[0,1,1,0]`, residues modulo11 `[0,0,0,0,0]`, residues modulo9 `[5,1,2,4,8]`, nonzero residues modulo3, four initial nonpalindromes 和 a final palindrome. This different-seed control asserts no196 membership.

## Original verification authority

- Source: [23570d84b6093edc5b02efbd62f43db56752afcc](https://github.com/taco-jpg/p196-algorithm/commit/23570d84b6093edc5b02efbd62f43db56752afcc).
- Permanent proof receipt: [1d6a3bb6c60f647acb370be7ec09d8793e653788](https://github.com/taco-jpg/p196-algorithm/commit/1d6a3bb6c60f647acb370be7ec09d8793e653788).
- Actual run: [51676643061](https://github.com/taco-jpg/p196-algorithm/actions/runs/51676643061), job159741703312.
- Four strict Lean4.19.0 builds, four pinned official SAME-object replays, one imported audit with five fully stated applications 和 axiom reports; all exit0.
- Nine actual processes,6.463930176 seconds recorded native process time.78 original dependency modules unchanged, zero old compilations/replays.

The four structural endpoints use only `propext`, `Classical.choice`, 和 `Quot.sound`. The finite control uses no axioms. Failed-run `sorryAx` diagnostics remain failure evidence only.

## Reusable source/object bundle

The complete original32-member bundle is `cohorts/23570d84b6093edc5b02efbd62f43db56752afcc/accepted_new_module_cache.tar.gz`,533434 bytes, SHA256 `aea5416b431552dec8a5075c8f7d7005e3c60380e2f2710a66d75a8a5cfe133d`. The adjacent manifest 和 verification JSON pin all source/object/log bytes. Four sources, four genuine objects, raw strict-build/replay/audit receipts, the imported intended-type source 和 dependency/snapshot inventories are included. No Lake companions were fabricated.

The frozen source headers record their earlier draft state. Acceptance is established by the actual source-bound receipt above; the accepted source bytes remain unchanged.

## Mathematical boundary

An all-time result about the actual196 orbit is still required. The criterion alone does not prove avoidance of `Original0110Grammar`. Incoming1110 restrictions 和 its complete-language pullback are separate continuations. Central main integration is separately coordinated; the isolated native receipt has `publish_to_main:false`.
