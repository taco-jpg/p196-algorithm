# Complete signed-word T5 fibre: verified source and continuation obstruction

**Status: LEAN VERIFIED for the four modules listed below. P196 remains unresolved.**

The exact source commit is [c16d291af6472273e768af4cef82380f68c30a80](https://github.com/taco-jpg/p196-algorithm/commit/c16d291af6472273e768af4cef82380f68c30a80). [Workflow51656466944](https://github.com/taco-jpg/p196-algorithm/actions/runs/51656466944), job159674958343, compiled all four modules, performed four fresh official kernel replays, and passed all30 imported endpoint audits. Allowed axioms were only `propext`, `Classical.choice`, and `Quot.sound`. The38 previously accepted imports were reused with unchanged objects, traces, and acceptance keys; no old import was rebuilt or officially replayed in this run.

## Mathematical statement

Let $R$ be ordinary decimal reverse-and-add, and put $M_h=10^h-1$. A word $A$ is listed least significant digit first, with every digit between0 and9. Suppose $h\ge5$ and its **entire** signed-difference word is

$$
\operatorname{signedDifferences}(A)
=[1,5]\mathbin{+\!+}[0]^{h-4}\mathbin{+\!+}[-5,-1].
$$

Set $q=10^h-\operatorname{val}_{10}(A)$ and $q_c=9\cdot10^{h-1}-52$. The verified statements establish:

1. $A$ has length$h$, the complement source is canonical, its actual integer is $M_hq$, and $10^{h-1}<q<10^h$.
2. $R(M_hq)=R(M_hq_c)$. Therefore $R^t(M_hq)=R^t(M_hq_c)$ for **every positive integer time**$t$.
3. The established five-addition bridge applies to this whole fibre:
   $$R^5(M_hq)=(10^{h+1}-1)\,11\cdot10^{h-1}.$$
4. All original states at times$0\le t\le5$ are nonpalindromic.
5. If$h$ is even, then$q\equiv5\pmod{11}$. The residue theorem actually applies to the larger full-width scalar first-sum fibre, without requiring a particular digit gauge.

This completes the arbitrary-gauge source extension of the existing canonical T5 bridge. It does **not** classify every possible five-addition return. Positive-time orbit equality is an all-time equality statement; it is not an all-time nonpalindromicity conclusion, because the canonical source's entire future remains unresolved.

## Guarded continuation consequence

`FamilySource h q` retains$h\ge5$, the original `X07GuardBridge.Guarded h q` condition, and an existential witness for the complete bounded word above. The canonical source supplies a nonempty control family.

Established scalar invariance preserves divisibility by11 from a positive initial quotient divisible by11. Such a scalar orbit cannot enter the complete T5 family at an even exponent, since every such source has residue5. In particular this applies to the published quotient17039 at exponent$2h$.

The ordinary-orbit theorem does not replace an unguarded excursion by a scalar orbit. It assumes the same exponent$2h$ and `Guarded (2*h) (quotientOrbit 17039 j)` for every preceding$j<t$, uses the existing exact guarded bridge, and excludes equality with a full-family source at that time. Odd-width gauges are not excluded by this argument; the existing explicit odd-width example prevents a parity-free claim.

## Lean files and endpoints

| Module | Principal verified endpoints |
|---|---|
| `P196.X07FiveReturnFullGauge.Source` | `realization_canonical`, `realization_factorization`, `realization_first_sum`, `realization_orbit_after_one`, `realization_five_additions`, `realization_all_nonpal` |
| `P196.X07FiveReturnFullGauge.Width` | `realization_quotient_bounds`, `realization_quotient_length` |
| `P196.X07FiveReturnFullGauge.Residue` | `even_source_mod11_of_same_step`, `multiple11_scalar_no_even_five_image` |
| `P196.X07FiveReturnFullGauge.Main` | `canonical_family_source`, `familySource_even_mod11`, `t11_scalar_no_full_five_source`, `t11_guarded_orbit_no_full_five_source` |

All names are in namespace`X07FiveReturnFullGauge`. The registry contains the full30-endpoint list. The proof uses the accepted signed-difference/pairword correspondence, original T5 dynamics, exact decimal bridge, and established quotient residue invariants directly. No old bridge or finite search is repeated.

## Exact acceptance evidence

- Source commit: `c16d291af6472273e768af4cef82380f68c30a80`.
- Canonical report SHA256: `c5c4aaf96aa2abf37bb0603bbc6d5b74697f33d4275800213207545aaebdd576`.
- Successful artifact17796852190,874597 bytes, SHA256 `4d1ae8c09b697b4df8136126ef3bf59065f07ce904c7d847909a63a41bcae49f`.
- Exact intake SHA256: `e53c7bba51506e3feb92c70fd58432e2ca740d1608550cf6b49f31b90ec2c561`.
- Pinned Lean4.19.0 and official checker source`e11f65c651edd58d68ba260015d2bfde5102cd7f`.
- Complete ledger:42 accepted entries, comprising the38 unchanged imports and four new modules. Incomplete replays:0.

The artifact retains each actual source, object, trace, generated `.ilean`, `.c`, hash files, the canonical report, emitted logs, runtime identity, and actual step outcomes. Per-module receipts bind the30 audits and recompute each accepted key from the exact toolchain/object/trace bytes. The three actual failed candidate histories and their narrow compiler repairs remain preserved; partial outputs from those runs were never promoted to acceptance.

## Continuing work

`Ancestry` and `Exit` are separate prepared proof attempts: an even-width charge-two ancestry bound before depth6, and the exact first guard exit for every literal realization. They import only the accepted four-module result and its existing38-module closure.

Later source-only `Nonrestart`, `Continuation`, `NonrestartOrbit`, `IncomingFour`, and `Compatibility` drafts attach the known next-exit chain to the same original T3/T5 orbit and exclude the displayed original T4/T5/T11 families there. Their compiler gates and additional dependency intake remain separate obligations. No all-family closure, infinite orbit, or actual196 reachability is claimed.
