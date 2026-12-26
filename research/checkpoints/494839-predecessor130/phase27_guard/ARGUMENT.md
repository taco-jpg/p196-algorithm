# Noncircular original LOW/N12 phase27 guard

Status: SOURCE_ONLY_NOT_INVOKED. This is a new four-declaration module. It has no compiled object, runtime receipt, or accepted theorem claim.

## Result

`Terminal20TwelvePhase27Guard.caps_phase20_low_twelve_phase27_prefix` keeps the original LOW/N12 hypotheses through `Q21[8] = 12`, with width at least 11. It proves `Q27.take7 = [14,13,6,4,6,5,2]` and `Q27[6] = 2`. It assumes neither `Q27[6] != 10` nor `Q36[4] = 15`.

The generic endpoint `caps_phase22_twelve_phase27_prefix` needs width at least 10 and the existing exact phase22 prefix parameterized by V in [5,16] and K at most 1.

## Noncircular proof route

1. Reuse `Terminal20TwelveForwardPrefix.caps_phase20_low_twelve_forward_tenth` (656f16c9d4a20d36f8235fbb48a1cb3e7d1a4a06). This endpoint has neither disputed guard.
2. Reuse the exact `seedCover` and phase22, phase23, phase24, phase25 certificates from `Terminal22N12Phase27Support` (847bc398ef1dccdd6e20e66496ee26a6bd5da1ad). Its targetGuard is nontrivial only at phase27. The four calls use phases23,24,25,26, where it is definitionally true.
3. A new literal projection checks that all68 existing phase26 rows have the first seven coefficients [17,5,1,12,3,2,0]. The saved rows are read structurally in the tree's inorder member order; no transition was reevaluated.
4. A new closed Fin2 theorem states that this fixed seven-prefix has output [14,13,6,4,6,5,2] at phase26 for either inward bit. These are two finite cases in one kernel proof obligation, not a performed computation or compiler result.
5. `ActualPrefixForward.caps_forward_prefix` (833866648ac7576893da7d2960736e2f97e4bd41) supplies the actual phase26 omitted-suffix carry and its exact output equation. The new proof applies the closed implication to that witness. It never substitutes a fresh independently chosen carry.
6. The accepted row-length API and retained `getD_take_before` give the same actual phase27 seventh coefficient. `caps_head_data` is correctly attributed to OuterHead (77b486505348da592d8383aae5a6f94d5a94be3a).

The five reach22--reach26 proof blocks are byte-exact copies of the corresponding prefix of the already compiled phase31 adapter. Its h27 assumption and guard27 block are not copied. Neither that adapter nor any h27-dependent actual consumer occurs in the new import closure.

## Consequence for the pending N12 exclusion

Once this new module and the pending N12 exclusion are verified, the derived value2 supplies the old not-ten premise. The original exclusion can therefore retain only the phase36 fifth15 guard. The current module does not import or promote that pending exclusion.

## Broader-cap boundary

`Spec.Construction` requires width at least23, so it supplies the width11 hypothesis. It does not supply the LOW/N12 coefficient selections. Accepted `Terminal20To22Profile` gives the phase20 second15/third9 and related actual carries, while accepted `Terminal31TenThirdBounds` only gives phase31 second10 and third between9 and13.

Accepted `Terminal36ResidualTwoHistories` (305758153ccb5a739972f8b290bab29ce894d934) starts with the full phase36 prefix [13,17,3,1,15]; its two earlier histories cannot be used to force that prefix from arbitrary caps. The native original `Terminal31Phase36FifteenProfile` (521889e83df90aae9e2559b1d6d0ea8d159d7eb8) likewise explicitly assumes phase36 fifth15. These do not remove the remaining h36 premise.

The separate source-only R5 refinement 5a8eb1a93eeb43c262eca8586dcabfc6bea2dd8c already gives phase27 seventh in {2,3,4,5,6} under stronger phase31/27/25 prefixes and phase23 seventh5, but it remains uncompiled and is unnecessary for this proof. No phase53 residual cover or broader census is imported.

## Execution boundary

All dependency objects remain original retained objects. No old proof, source target, payload, archive, native command, transition census, or ref was executed or modified. The new source has four axiom-print commands for later verification. Source review and compilation remain separate.
