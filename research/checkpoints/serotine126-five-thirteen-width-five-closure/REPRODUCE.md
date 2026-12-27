# Reproduction

Run `node reproduce.mjs` in this packet directory. The reproducer reads the complete saved UTF-8 inputs, source/audit, exact API maps, and bounded occupancy parts, then compares the exact serialized author result. It executes static text/hash/interface checks only. It does not run Lean, new or accepted scalar diagnostics, a native gate, original endpoints, a binary reader, or an intake.
