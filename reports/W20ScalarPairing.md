# Exact scalar-stock pairing for the W20 complete-return assembly

Status: PENDING canonical compilation, official replay and axiom audit. P196 remains unresolved.

Direct list identities reuse pairs_frame for clock-zero stock and clock-one one/two-cell stock. Independent normalized side blocks and the original physical window are retained. This is a dependency of the unfinished global assembly, not a cap or return witness.

Sources: ScalarPairing.lean. Existing verified normalization, head domains, prefix projection and pairing facts are reused. All original cap rows remain independently indexed.

Actual code, finite tables, witnesses, graphs, assembly controls and incomplete .lean.txt drafts are saved in research/checkpoints/494839-w20-window45_and_assembly. The1920 sampled edges check assembly geometry; they are not a closed cap. The full assembly theorem remains pending. Issue481/8024998089 and8025112903.

Receipt after success: reports/research/W20PrefixWindow45/verification.json. The verifier, toolchain, official replay and allowed-axiom policy are unchanged.
