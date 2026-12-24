# Incoming T4 和 shared compatibility review

**Static API 和 specification review: PASS.** No concrete source fix is required by this review. All continuation statements remain **SOURCE_ONLY**; this reviewer ran no compiler, checker, or proof gate.

## Reviewed exact versions

| Source | SHA256 |
| --- | --- |
| `IncomingFour.lean.txt` | `d240dca6c2e6295017d7ed4cdca036f6c363b52fe2710d3bb1a2b87d19170da8` |
| `Compatibility.lean.txt` | `cf357e0f93c92f71bba03256ee4894dba3c2a679d9a7749ab64e464ac0dcab8d` |
| `Nonrestart.lean.txt` | `a278b0c7a7f07bb3aecfcb820e59069eb71efca1633d2c4b72070cbd13ab74fb` |
| `NonrestartOrbit.lean.txt` | `2fcfc301bbcacb0b5121f3ec07d4a046f40a62ed67b5bb99781465b1e5d9de11` |

The exact researcher19 API sources inspected were accepted `X07FourStep.Complete` SHA256 `32a9d19b2883ff54708dbe44e39763020e045861bfd5c20b364557080a71dfb6` 和 `X07FourStep.Source` SHA256 `05903d3c9d58a157915fd24a9119ebaf0f019bf0964e2ca2dc8c339a6696f3ee`. Their established results are consumed directly; their dynamics are not reproved here.

## Exact T4 family binding

`FourFamilySource family m q` quantifies an arbitrary bounded digit list whose **complete** signed-difference word equals that of `sourceA (originalQuadrant family m)`. The same original family, parameter `m`, quotient relation, 和 guarded exponent are retained. Equality of complete signed words forces equality of lengths using accepted `signed_differences_length`, `sourceA_length`, 和 `original_width`; the width is not imposed through a replacement prefix predicate.

| Original family | Original width | Initial signed prefix |
| --- | --- | --- |
| `false` | `9 + 10*m` | `[7, 9]` |
| `true` | `13 + 22*m` | `[5, -5]` |

Those prefixes follow directly from accepted `sourceA_pair_half`, `half_signed_differences`, 和 the original initial blocks. All parameters, including both alternating parities, remain quantified.

At the actual next-exit quotient `88*10^(h-1)+22`, width equality `originalWidth family m=h+1` forces the complement value `12*10^(h-1)-22`. The original widths are at least nine, so the general `k≥6` numeric prefix lemma applies. For `12*10^(k-2)-22`, its low four-digit block is `9978` 和 its high four-digit block is `1199`. Accepted `outer_literal` therefore recovers signed prefix `[7,6,0,0]`, hence initial pair `[7,6]`. This conflicts with both original prefixes. The argument covers every bounded full-word realization, including alternative gauges, without recomputing any T4 orbit.

The T3-specific IncomingFour consumer retains the source guard, first-exit bound, first-sum nonpalindrome premise, larger target exponent, target guard, 和 exact three-addition return. Accepted rigidity supplies precisely `k=h+1` 和 `Q=11*10^(h-1)`; the accepted next-exit chain then supplies the same actual quotient at scalar time four. Its original-width equality is transported through that exact `k=h+1` equality.

## T11 和 shared original-time scope

The T11 exclusion consumes accepted `short_output_no_doubling_prefix` 和 `family_source_prefix`. The accepted T11 `FamilySource` still requires a nonempty palindromic count list, bounded realizing digits, equality to its complete signed word, the quotient equation, 和 its guard. None of these premises is dropped or replaced with an informal prefix condition.

The common compatibility row applies for every `h≥3` at the fixed actual exponent `h+1`. It reuses the guarded continuation, exact fourth/fifth values, 和 no-three-return theorem from `next_exit_at_every_width`. The original T3 consumer transports these facts along the same ordinary orbit to times `3+4=7` 和 `3+5=8`; its excluded subsequent T3 endpoint is original time `7+3=10`. The existing T5 consumer keeps its corresponding original times nine 和 twelve. Every ordinary-number identification uses the same positive repunit factor or accepted orbit composition.

The strengthened T5 exclusion premise `3≤h` is sufficient for its unchanged proof: it supplies `h-3+2=h-1` 和 `h+1-2=h-1`. The first-sum lemma obtains its own width bound from hypothetical family membership. Callers requiring weakening from `5≤h` now perform it explicitly. Thus the new common row includes `h=3,4` without introducing an unsupported T5 source-width assumption.

## Acceptance boundary 和 dependencies

The exclusions concern the specified full T5 word, the two original full T4 word families, the accepted T11 grammar, 和 larger-exponent three-addition guarded returns. They do not classify arbitrary four-, five-, or eleven-addition returns, prove an infinite closed transition system, or resolve P196.

The pending Exit, Continuation, Nonrestart, NonrestartOrbit, IncomingFour, 和 Compatibility sources remain outside the initial four-module gate. Any later scoped verification also needs the separately accepted researcher19 Complete source/object dependency chain. In particular, `Complete` imports `Source`, `Dynamics`, `Terminal`, 和 the non-`P196` root module `EndpointAMinimal`; that root dependency must remain available with its accepted provenance. Existing LiteralPrefix, Predecessors, NextExit, Rigidity, 和 T11 Main results likewise require their existing accepted dependencies. This source review supplies no substitute for compilation, exact-object replay, or the later imported-axiom audit.
