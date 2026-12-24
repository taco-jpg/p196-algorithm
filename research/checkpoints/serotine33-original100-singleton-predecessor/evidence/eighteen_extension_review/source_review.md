# Independent review: singleton forcing 和 finite-pattern consumers

Verdict: SEMANTIC/API SOURCE REVIEW PASS, pending dependency publication 和 all native verification gates. No reviewed Lean source was edited. No Lean compiler, kernel checker, arithmetic script, trajectory search, or enumeration was launched by this reviewer.

## Bound sources

| Source | SHA256 |
| --- | --- |
| `PatternEighteenExtension.lean` | `4d0d3411d0e36276cf32dda27370f6a00fb0ac4a903018ba8644d20c9e9c9ca3` |
| `RunEndpointForcing.lean` | `90d9504eacc86a70eec3db11f2c4f7c28fb8bed4b104565e05614e9b4e2b9853` |
| `PatternFourteenOneNine.lean` | `4a76c9afdcc1194be9b0e3d0a6bbb576e6a6914c208d63d7494b70b8ba2fe9b5` |
| `SingletonSecondScalar.lean` | `8911a8e0980a1f29d03bb24990196ce2bac01b176a7240f15bff004bd4e39f32` |
| `PatternZeroEighteen.lean`, current public-reset component | `d1b8f73308ce04b895acd04e8b057899d24be9deb66c1fd5a8c77e520e48caf6` |
| `PatternFourteen.lean` | `09487149cc5cc7832772601c4517ace02fab92aa5c7eecc1051780e0d212bffc` |
| `RunCompletion.lean` | `407780cda675065dba226113854893c7a89a512b8921ba98073ea78a262bdc84` |

All paths above are relative to `work/lean/P196/Direct196History100/`. Pending continuation source is reviewed as source; none of its theorems is declared accepted by this review. Accepted foundation APIs were consulted for their existing interfaces, without repeating proofs or gates.

## Eighteen extension

The generic theorem assumes one bounded symmetric original row `q`, actual original overflow, actual next-row nongrowth, whole second-successor smallness, 和 the original pattern `0,0,18,9` at indices `j` through `j+3`. It concludes

\[
j+4<L,\qquad q(j+4)=18,\qquad
\operatorname{carry}(\operatorname{nextColumns}(q,L),L-(j+4))=1.
\]

The maximal-run witness is obtained for the nine at `j+3`. The whole-smallness outer restriction makes `q 0` nonnine; original symmetry makes `q (L-1)` nonnine. Consequently the run has actual internal endpoints `0<a`, `b<L` 和 nonnine flanks.

The witness satisfies `a≤j+3< b`. If `a≠j+3`, natural-number arithmetic places `j+2` inside the run. That would force `q(j+2)=9`, contradicting its supplied value `18`. Thus `a=j+3`. This uses no unstated lower bound on `j`.

The truncating subtraction in the left flank is safe: `j+3-1=j+2` for every natural `j`. The existing reset theorem requires only `j+2<L`, which follows from `j+3<L`, 和 supplies exactly `carry (nextColumns q L) (j+3)=0`. It is the inlet required by `hundred_nine_run_eighteen_zero_inlet`, with no shift or alternate carry path.

The endpoint-forcing theorem returns `b=(j+3)+1`, `q b=18`, 和 the actual reflected successor inlet `carry (nextColumns q L) (L-b)=1`. Therefore `b=j+4`, with the strict upper bound inherited from the maximal-run witness. Rewriting `b` establishes all three advertised conclusions. Since `j+4<L`, the reflected index remains within the first-successor row; no saturated subtraction artifact is used.

The canonical wrapper retains all three actual clock hypotheses. It obtains whole second-successor smallness from the accepted canonical100 palindrome criterion. The actual196 wrapper only transports that conditional assertion through the accepted `orbit_add` identity. Neither wrapper asserts that the pattern occurs on the orbit of `196`.

## Physical endpoint-forcing bridge

`overflow_nine_run_second_values_iff` matches the inspected interface of `nongrowth_run_small_values_iff`. Its strict-interior count is `n=b-a-1`, with `a+1+n=b` justified by `a<b`. The generic interval theorem places no positive lower bound on `n`, so it applies when `b=a+1` 和 `n=0`.

Both endpoint values come from the existing same-source first-overflow shape theorems. The strict-interior shape premise is empty for a singleton, which is precisely the intended case. The resulting `LongRunSmallValues` proposition is definitionally the stated `LocalLongRunSmall`; no new equality or omitted premise is needed for the final `exact`.

For a first successor of width `L+1`, the reflected index of an output position `i` is `(L+1)-1-i=L-i`. At the right endpoint `b`, its exterior inlet is therefore `carry r (L-b)`, while the left exterior inlet is `carry r a`. These match both the physical interval theorem 和 the singleton scalar consequences. The successor carry bounds use `overflow_bound` 和 `carry_bounded` at indices within width `L+1`.

For the fourteen flank, `b=a+1` invokes the exact zero-interior scalar consequence. Its complement, together with `a<b`, gives `a+1<b` 和 invokes the existing positive-interior guard. That guard permits a left fourteen only with left inlet zero. The split covers every nonempty original nine run.

For the eighteen flank with left inlet zero, the positive-interior guard is contradictory. The only remaining length is one original nine. The scalar singleton consequence then forces the opposite flank eighteen 和 its actual exterior inlet one. The returned conjunction keeps the singleton length, opposite coefficient, 和 reflected actual carry together.

All generic hypotheses, canonical clock hypotheses, 和 actual196 time transports remain present. No mathematical or API mismatch was found in the seven public endpoint-forcing declarations.

## Fourteen obstruction with one following nine

`hundred_fourteen_one_nine_impossible` requires only the original three positions `x,14,9`, with `x≠9` 和 `digitWeight x≥5`. The maximal run containing `j+2` starts exactly at `j+2`: an earlier start would include the preceding fourteen, contradicting the run definition. The proof does not assume a second nine.

The new endpoint-forcing API supplies actual successor inlet zero at `j+2` for every possible nonempty run length. The existing `overflow_fourteen_predecessor_carry` supplies actual successor inlet one at that same index from the original pair `x,14`. Its required bound `j+1<L` follows from the supplied `j+2<L`. Thus the contradiction is between two values of precisely the same carry function 和 index.

The canonical 和 actual196 wrappers preserve the full actual100 clock 和 are conditional no-palindrome results. The original predecessor theorem is reused through the bundle, rather than reproved.

## Dependency packaging observation

At inspection time, `work/lean/P196/Direct196History100/PatternBundle.lean` was not installed. The historical frozen group at `work/pattern_bundle/frozen/PatternBundle.lean`, SHA256 `daaee8fe5ca5dd6a5379c7f1bc19796c25878157547d751c9db44d2977e98449`, still declares `zero_zero_eighteen_prefix_resets` private. That historical group cannot provide the public theorem required by the extension.

The current component `PatternZeroEighteen.lean`, SHA256 `d1b8f73308ce04b895acd04e8b057899d24be9deb66c1fd5a8c77e520e48caf6`, makes the same reset theorem public 和 adds its axiom-print endpoint. The root confirmed that a separate version2 bundle is being generated from this component, while the earlier group remains historical 和 uncompiled. This review checks the intended dependency against that exact public component. It does not assume that a version2 bundle has already been installed, compiled, or accepted.

No additional likely elaboration defect was found by source inspection. The packaging requirement above remains separate from the mathematical review, 和 all modules still require their genuine queued native gates.
