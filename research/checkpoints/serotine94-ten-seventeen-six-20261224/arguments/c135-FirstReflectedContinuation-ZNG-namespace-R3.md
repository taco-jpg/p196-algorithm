# FirstReflectedContinuation: exact ZNG namespace repair R3

Status: SOURCE_REPAIR_UNCOMPILED. This is a namespace-scope correction, with no new mathematical claim or native acceptance.

## Observed original failure

Run 51960337844, job 160651914768, published evidence a19925835631d2de92df985a242625339cad8f1a. The exact original compiler log is cc0c66306b84e155f76e9f8b3ec68c212f401071, 800 bytes,SHA256 43f55f487d47da40a8854c55c90e3e82bd878434379ebc4ce5fcd90e3f56122b. It contains exactly five unknown-identifier ZNG errors, at 56:10, 74:14, 77:14, 80:14, 83:14. The corresponding exact compile receipt is 99eab7d39a15af6635914a8bb08196bc8d75339b, 1137 bytes,SHA256 7541f6489bf76aed91aef85bb53cf60c390d663d1e196cb4437e9c58dc90f403; it binds that log, reports return code 1, and retains the original strict settings and resource limits.

The failed source 73998b644dc4b0c93a03241944f8742a6bb58e9d is the literal selected FirstReflectedContinuation record in DATA 6bac43a59ee91220636c30163db3f3307a9594c5. The five reported positions match its only five ZNG uses: the private delegated helper premise and the four upper cut annotations.

## Exact change

Insert the following single 48-byte line immediately after the existing AZeroFullColumns namespace open:

```lean
open Direct196Overflow.AZeroJ4ZeroFZeroFollower
```

The selected successor is d0b550183e4f5c8b7560b44756744faf8b0014f8, 12421 bytes,SHA256 8e5067639d65f4ebcc671b67480b18e7a37ea37618da3713200d3ec60639e7cb. Removing exactly that inserted line recovers the complete failed source byte-for-byte.

## Existing predicate owner and import route

The genuine original owner is P196.Direct196Overflow.AZeroJ4ZeroFZeroFollower, source d969476465775bfe43bfa94b46424878a37a1e27, 15148 bytes,SHA256 57f4a450b3ccf5febad2838deb5b92e007ac6cce77fdd32674ef161c0825fe6a. Its exact declaration is:

```lean
def ZNG (s : State) (lo hi : Nat) : Prop :=
  s.overflow=0 ∧ s.low=lo ∧ s.high=hi
```

It is already loaded by the unchanged import chain:
FirstReflectedContinuation -> ZeroFLowerTransport (12c00d3c) -> PNineLowerContinuation (946f87d8) -> ZeroFZeroFollower (d9694764).
The new line makes the existing qualified definition visible at the five unqualified uses. No predicate is copied, relocated, redefined or weakened. No new import, original provider, carrier or proof process is required.

## Literal preservation

All import lines remain unchanged. The complete section beginning at set_option Elab.async false is byte-literal, including all five declarations: P1FirstReflectedContinuation, inherited_nongrowing_equations, eleven_next_l_high, physical_p_one_first_reflected_continuation, and physical_p_one_reflected_entry_with_continuation.

Both public types retain their complete 11 and 14 inputs, conclusions and ordered applications. The private nine-argument constant delegation is unchanged. The selected audit 9879731298d421f28d9e0bc565ad3867f07d7091 remains literal, 3406 bytes,SHA256 978a25d8067925e98ba9b842b4b60b26d79d87b9d0cf7cacd6e21cce9fe69283. It contains no unqualified ZNG use and needs no scope edit.

## Bounded later-module inspection

The later selected source 61bc79df7dd2b51053a9e0c81e46100048113251, FirstReflectedSixNineContinuation, already opens the exact owner namespace. It has no ZNG token; its ZBalance occurrence is in scope. Its audit 32fc416c1764d8c0217805db19626bbce865825f has no ZNG/ZGC/ZBalance token.

The later selected source 044f76af52b8190e003409c26b7eb203762c57ff, FirstReflectedSixNoEleven, also opens the exact owner. It has no ZNG token; its ZBalance occurrence is in scope. Its audit bf2f4a70e2a19866298234061933585f9df84a56 opens the owner for its own ZBalance occurrence.

These later source/audit bytes remain unchanged. This is a bounded namespace inspection, not a claim that their unattempted native stages passed.

## Verification boundary

The repair has exact immutable source readback and an explicit full forward/inverse span. Source/header/audit/import checks are static. Compilation, official replay and imported-type/axiom audits of the repaired module remain pending. The two earlier successful modules are untouched; no accepted proof is rerun, no native job is launched, and no active control or ref is changed. Original intake remains root-owned. P196 remains undecided.
