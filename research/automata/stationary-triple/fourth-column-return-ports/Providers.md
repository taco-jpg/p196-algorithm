> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/stationary-fourth-return/Providers.md).

# Input pins

The shared read-only S159/lib provider is the [accepted restoration](https://github.com/taco-jpg/p196-algorithm/blob/0d3d072e2517c7107a83c89361edece43b12dba7/research/checkpoints/stationary-physical-refinement/README.md) with its [single-column addition](https://github.com/taco-jpg/p196-algorithm/blob/f8c821672a1a445ba70f47a3d68ac027fb89e3a9/research/checkpoints/stationary-physical-refinement/SingleReference.md). SHA-256 pairs read on this host follow.

| Module in P196.UniformSixRelaxationProbe | Source | Object |
| --- | --- | --- |
| StationarySingleReference | 8fc0f80707994b027df6f9d1759d9b5a00a8549f02272882b3e40c56b36af76a | 9757541e17d620fcc78d2abc1e85c449cb5771515ab6c51ad6b8ce8c9b03ed2a |
| StationaryFourthFinite | 1d79731b51a6db91dd3c780d20a765e12edf87ea7a57bd4984a3ca2c54e20f01 | 4fd36d12feb61a14ac50ea875eebbad213efcfb69613422f6d3cfa54c6b04535 |
| StationaryJumpPhysical | d7dc055661620dd52a8d9ab4aaa9c83c36418ac285e4bb88c4216ce0c03022b3 | ee6964150adc2558bf69aaad91d2b73442dea44333e90582a5f03d03eccb9d46 |
| StationaryJumpRanks | a5e9ccdb0299003a8a224b629e4ef759ecef5fa12faef1f0d37b8e87c47e20e2 | 9a838ee29b9c35d4599995551c9d96b33b571b5c3a5616ea7c29b7c6d8e1b00c |

Reuse the accepted objects. StationaryFourthFinite.mem_ports is used to retain each actual v and inlet through the original 19-pair parametrization. No accepted dependency was rebuilt or replayed.

For reuse of this packet, run `python3 restore.py NEW` with a fresh directory. This checks hashes and restores the verified local modules under NEW/src and NEW/lib. Add NEW/lib before the S159 provider in LEAN_PATH. For separate verification, copy the selected source snapshots with only the final .txt removed under src/ in a fresh directory. Create empty lib and evidence directories. The supplied gate.py is adapted from the 0d3d072e wrapper with top-level module names, two search paths and multiline axiom-set parsing. It expects shared/lean-4.19.0-linux, shared/rot-checker/.lake/build/bin/lean4checker, and shared/decimal-stationary/lean/.lake/S159/lib. Adjust only machine-specific locations. The required tool hashes are in gate.py and each run.json. Run the listed module commands in order. The gate uses one thread, strict warnings, at most 8 GiB address space and 1200 CPU seconds per stage.
