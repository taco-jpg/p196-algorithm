# Existing runtime 和 recovered import closure

The official Lean4.19.0 compiler 和 official checker are already installed. This recovery creates an isolated symlink overlay; original proof files 和 binaries remain unchanged. No compiler, checker, solver, or workflow was executed.

## Runtime

- Compiler: `/workspace/scratch/41adaf5a294f/toolchains/lean-4.19.0-linux/bin/lean`
- Lake: `/workspace/scratch/41adaf5a294f/toolchains/lean-4.19.0-linux/bin/lake`
- Checker: `/workspace/scratch/aaec22e94ece/lean4checker/.lake/build/bin/lean4checker`
- Checker Git HEAD: `e11f65c651edd58d68ba260015d2bfde5102cd7f`; tracked source clean.
- Runtime version evidence: `Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)` from the preserved manifest, supported by current executable-hash matches.
- Runtime manifest: `/workspace/scratch/41adaf5a294f/toolchains/runtime_manifest.json`; SHA256 `0731067ccc520c6882651ddc8386d1dbb8b9f34634a991a0192d4a3a3ee80283`.
- Runtime recovery evidence: `runtime_recovery.json`.

## Import overlay

`/workspace/scratch/ac321dc2a3e3/lean_env` contains the complete 63-module source/object closure for `TransparentFourthCountSplit` 和 `TransparentFourthCycle`. All54 earlier dependency hashes match. Direct imports resolve to the recovered project objects or hash-verified official runtime objects. No source/object collisions or missing imports remain. `import_closure.json` records every chosen original path, overlay path, byte count, hash, 和 direct import.

The unfinished legacy `TransparentFourthCount` source has no saved object 和 remains outside the overlay. Its original source is preserved in `fourth_support`.

Use `LEAN_SYSROOT=/workspace/scratch/41adaf5a294f/toolchains/lean-4.19.0-linux`, `LEAN_NUM_THREADS=1`, the runtime `bin` directory at the start of `PATH`, 和 `LEAN_PATH=/workspace/scratch/ac321dc2a3e3/lean_env`. New proof modules can be written into this overlay under new names. Existing symlink targets must remain unchanged. Preserve the one-CPU,8GiB,1200-second per-module constraints in the execution runner.

## Canonical integration limitation

The inspected canonical verifier at commit `20e0cb35872ba24074577f4fdc81810820782273` reuses an accepted replay only when the original ledger entry in `lean/.lake/kernel-replay-ok.json` matches the exact toolchain text, `.olean` bytes, 和 optional Lake `.trace` bytes. Successful standalone logs do not create a canonical ledger entry. The preceding Lake build stage still runs; exact cache/trace controls build reuse. This recovery does not reconstruct a ledger, repeat accepted proofs, or claim canonical integration.

The runtime's complete historical4617-entry inventory was not rehashed again. Current compiler, Lake, checker, 和 required direct runtime-import bytes were checked against their existing pins. Root's new execution runner will supply actual new-proof build, replay, 和 endpoint-audit evidence.
