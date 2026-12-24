# Exterior-port transport of the partial W20 checker

Status: LEAN-VERIFIED. Canonical compilation, official kernel replay and endpoint audit passed for source e3daa7fa3883510d57441a65b93c2f9e4057f73a. P196 remains unresolved.

Only the known exterior ports repeat after80/160. The source, target and supplied inward carry remain arbitrary; no actual-row or scalar-inlet periodicity is assumed.

Sources: PrefixTransport.lean. Existing verified normalization, head domains, prefix projection and pairing facts are reused. All original cap rows remain independently indexed.

Actual code, finite tables, witnesses, graphs, assembly controls and incomplete .lean.txt drafts are saved in research/checkpoints/494839-w20-window45_and_assembly. The1920 sampled edges check assembly geometry; they are not a closed cap. The full assembly theorem remains pending. Issue481/8024998089 and8025112903.

Receipt after success: reports/research/W20PrefixWindow45/verification.json. The verifier, toolchain, official replay and allowed-axiom policy are unchanged.

<!-- w20-window-reconciliation:start -->

## Canonical reconciliation

Verification: LEAN-VERIFIED for the registered endpoints of this group. The accepted source cohort is `e3daa7fa3883510d57441a65b93c2f9e4057f73a`; its receipt and source manifest remain unchanged. Canonical reconciliation source `2769d8645037f2d0a459ef804a2adb72b68ef66d` against main `679f0fd3b83168d6055bae55d3933a1ebafd38e7` passed 21 selected builds, 78 endpoint audits, and official replay or exact accepted-key reuse for all 21 modules. This is a selected-module reconciliation; P196 remains unresolved.

[Canonical receipt](research/W20WindowReconciliation/verification.json) · [Source manifest](research/W20WindowReconciliation/source_manifest.json) · [Accepted cohorts](research/W20WindowReconciliation/cohorts.json) · [Cache binding](research/W20WindowReconciliation/cache-binding.json)

<!-- w20-window-reconciliation:end -->
