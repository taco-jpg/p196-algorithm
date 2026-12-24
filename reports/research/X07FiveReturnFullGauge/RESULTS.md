# Complete signed-word T5 fibre: verified source 和 continuation obstruction

**Status: LEAN VERIFIED for six modules /36 registered endpoints. P196 remains unresolved.**

The initial four-module result is recorded first. Ancestry/Exit are separately accepted at [8a07ceae](https://github.com/taco-jpg/p196-algorithm/commit/8a07ceae7a2e9a3af866f9899b4bbf7d687df37a), [run51659479459](https://github.com/taco-jpg/p196-algorithm/actions/runs/51659479459), with independent actual artifact binding.

The exact source commit is [c16d291af6472273e768af4cef82380f68c30a80](https://github.com/taco-jpg/p196-algorithm/commit/c16d291af6472273e768af4cef82380f68c30a80). [Workflow51656466944](https://github.com/taco-jpg/p196-algorithm/actions/runs/51656466944), job159674958343, compiled all four modules, performed four fresh official kernel replays, 和 passed all30 imported endpoint audits. Allowed axioms were only `propext`, `Classical.choice`, 和 `Quot.sound`. The38 previously accepted imports were reused with unchanged objects, traces, 和 acceptance keys; no old import was rebuilt or officially replayed in this run.

## Mathematical statement

Let $R$ be ordinary decimal reverse-和-add, 和 put $M_h=10^h-1$. A word $A$ is listed least significant digit first, with every digit between0 and9. Suppose $h\ge5$ 和 its **entire** signed-difference word is

$$
\operatorname{signedDifferences}(A)
=[1,5]\mathbin{+\!+}[0]^{h-4}\mathbin{+\!+}[-5,-1].
$$

Set $q=10^h-\operatorname{val}_{10}(A)$ 和 $q_c=9\cdot10^{h-1}-52$. The verified statements establish:

1. $A$ has length$h$, the complement source is canonical, its actual integer is $M_hq$, 和 $10^{h-1}<q<10^h$.
2. $R(M_hq)=R(M_hq_c)$. Therefore $R^t(M_hq)=R^t(M_hq_c)$ for **every positive integer time**$t$.
3. The established five-addition bridge applies to this whole fibre:
   $$R^5(M_hq)=(10^{h+1}-1)\,11\cdot10^{h-1}.$$
4. All original states at times$0\le t\le5$ are nonpalindromic.
5. If$h$ is even, then$q\equiv5\pmod{11}$. The residue theorem actually applies to the larger full-width scalar first-sum fibre, without requiring a particular digit gauge.

This completes the arbitrary-gauge source extension of the existing canonical T5 bridge. It does **not** classify every possible five-addition return. Positive-time orbit equality is an all-time equality statement; it is not an all-time nonpalindromicity conclusion, because the canonical source's entire future remains unresolved.

## Guarded continuation consequence

`FamilySource h q` retains$h\ge5$, the original `X07GuardBridge.Guarded h q` condition, 和 an existential witness for the complete bounded word above. The canonical source supplies a nonempty control family.

Established scalar invariance preserves divisibility by11 from a positive initial quotient divisible by11. Such a scalar orbit cannot enter the complete T5 family at an even exponent, since every such source has residue5. In particular this applies to the published quotient17039 at exponent$2h$.

The ordinary-orbit theorem does not replace an unguarded excursion by a scalar orbit. It assumes the same exponent$2h$ 和 `Guarded (2*h) (quotientOrbit 17039 j)` for every preceding$j<t$, uses the existing exact guarded bridge, 和 excludes equality with a full-family source at that time. Odd-width gauges are not excluded by this argument; the existing explicit odd-width example prevents a parity-free claim.

## Lean files 和 endpoints

| Module | Principal verified endpoints |
|---|---|
| `P196.X07FiveReturnFullGauge.Source` | `realization_canonical`, `realization_factorization`, `realization_first_sum`, `realization_orbit_after_one`, `realization_five_additions`, `realization_all_nonpal` |
| `P196.X07FiveReturnFullGauge.Width` | `realization_quotient_bounds`, `realization_quotient_length` |
| `P196.X07FiveReturnFullGauge.Residue` | `even_source_mod11_of_same_step`, `multiple11_scalar_no_even_five_image` |
| `P196.X07FiveReturnFullGauge.Main` | `canonical_family_source`, `familySource_even_mod11`, `t11_scalar_no_full_five_source`, `t11_guarded_orbit_no_full_five_source` |

All names are in namespace`X07FiveReturnFullGauge`. The registry contains the full30-endpoint list. The proof uses the accepted signed-difference/pairword correspondence, original T5 dynamics, exact decimal bridge, 和 established quotient residue invariants directly. No old bridge or finite search is repeated.

## Exact acceptance evidence

- Source commit: `c16d291af6472273e768af4cef82380f68c30a80`.
- Canonical report SHA256: `c5c4aaf96aa2abf37bb0603bbc6d5b74697f33d4275800213207545aaebdd576`.
- Successful artifact17796852190,874597 bytes, SHA256 `4d1ae8c09b697b4df8136126ef3bf59065f07ce904c7d847909a63a41bcae49f`.
- Exact intake SHA256: `e53c7bba51506e3feb92c70fd58432e2ca740d1608550cf6b49f31b90ec2c561`.
- Pinned Lean4.19.0 和 official checker source`e11f65c651edd58d68ba260015d2bfde5102cd7f`.
- Complete ledger:42 accepted entries, comprising the38 unchanged imports 和 four new modules. Incomplete replays:0.

The artifact retains each actual source, object, trace, generated `.ilean`, `.c`, hash files, the canonical report, emitted logs, runtime identity, 和 actual step outcomes. Per-module receipts bind the30 audits 和 recompute each accepted key from the exact toolchain/object/trace bytes. The three actual failed candidate histories 和 their narrow compiler repairs remain preserved; partial outputs from those runs were never promoted to acceptance.

## Verified exact first exit

For every complete bounded signed-word realization above, Exit proves
$$R(M_hq)=M_h(115\cdot10^{h-2}-50)>M_h10^h.$$
This exact formula for every $h\ge5$ follows from the existing canonical phase, with no finite-width search. The four endpoints are reference_first_sum_formula, realization_first_sum_formula, realization_exits_guard, 和 familySource_exits_guard.

## Verified even-width ancestry

For a positive start $u\equiv2\pmod9$, even $h$, 和 FamilySource h (quotientOrbit u t), Ancestry proves $t<6$. Endpoint full_even_source_ancestry_bound directly reuses the established six-step absorption into divisibility by11 和 full even-source residue5.

The ordinary consumer guarded_full_even_source_ancestry_bound retains the same exponent, every previous guard, the actual equality $R^t(M_hu)=M_hq$, 和 FamilySource h q. It does not identify an unguarded excursion with a scalar orbit.

## Continuation acceptance evidence

Actual source8a07ceae7a2e9a3af866f9899b4bbf7d687df37a, run51659479459, job159684904205: six selected modules,36 imported audits,four unchanged accepted keys,two fresh official replays,zero incomplete. All42 old accepted inputs stayed unchanged; no old proof was executed. Final ledger44.

Original artifact17798605579 has1060908 bytes and85 files, SHA256 1a24e8faa8f1fdda44a0b1a50b9f40d7ea34963ae148e8499115bd392284d934. Its permanent Git blob is7cfd2e18009bf58deab2c73ea9f91942636df891. Canonical report SHA25677853673d33bc02d7a17143be5fb69fc06cd0536f9397616a5ff5317c5934a41; intake667a3971a6576d4aaa10d447989d2b6ea6c0722ff2a939a8df52c66845ab230f; independent reviewbf4c910bb80b75b1cab2594185903bc5ca051589efa06a1336457677a33a5419.

The complete artifact preserves all actual source/object/trace/generated auxiliary bytes, logs, native acceptance keys, runtime identity and36 audit results. Only the standard permitted axioms occur. The earlier6327191f/run51658512579 failed attempt remains preserved with all78 files; its single redundant-tactic repair changed no theorem statement.

## Continuing mathematical work

FastAbsorption is separately source-reviewed 和 uncompiled: first scalar successor width/residue, absorption by time2, no later even-width full source, 和 a proposed sharper $t<5$ bound with uniqueness. Its seven endpoints are outside both accepted runs. These are scalar statements after the ordinary guard exit.

Later source-only Nonrestart, Continuation, NonrestartOrbit, IncomingFour 和 Compatibility concern the same original T3/T5 next-exit orbit 和 the displayed T4/T5/T11 families. Their additional accepted-object intake 和 gates remain separate. Researcher71 owns the complementary canonical first-positive-larger-return minimality; the accepted positive-time orbit equality will transport that endpoint to the full fibre.

No complete return-family closure, infinite palindrome-free orbit, original196 reachability, or fresh-main repository-wide acceptance is claimed.
