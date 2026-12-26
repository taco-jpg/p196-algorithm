# FiveNine38 recursion diagnostic

Source only; uncompiled. P196 remains undecided.

The sole executable source change is `set_option maxRecDepth 100000` to `set_option maxRecDepth 1024`. The complete inverse restores the original source. Every declaration, mathematical proof body, public type, original 19 binders / 16 premises, and audit remains byte-identical. Memory, CPU, wall-time, and stack bounds are not increased.

The first original native compile aborted with a stack overflow and did not identify a declaration. The smaller recursion setting is a diagnostic, not a validated fix or a claim of localization. Historical source and control approvals are preserved as historical evidence only; genuine new review and native validation are pending. All accepted input records remain exact, and no old calculation, accepted-proof replay, provider acquisition, or ref action occurs in this packet.
