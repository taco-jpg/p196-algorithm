# MiddleSupport private arithmetic isolation

The exact failed native MiddleSupport source is retained whole. Its compiler log reports only an out-of-memory panic, so no declaration or internal tactic hotspot has been observed. This candidate changes one private proof, middle_future_scalar, while preserving its complete header, every other declaration, the whole public proof/type, imports, SAME witnesses, and the full literal audit.

The replacement separates the guarded q19/q20 cases and four bounded carry bits, then uses closed reductions. Its only omega call proves a binary bound in an isolated context. The identical replacement proof has passed a new standalone compile, official same-object replay, and expanded literal imported audit under 60 CPU/wall seconds, 8 GiB, one CPU and 64 MiB stack. The original full endpoint remains uncompiled. Its original 1200-second native resource contract is unchanged.

The first isolated attempt failed before elaboration because Std.Tactic.Omega does not exist in this Lean 4.19 runtime. That complete failed source, log and receipt are preserved. The corrected import uses the actual Lean.Elab.Tactic.Omega module; no proof or audit changed between those two isolated attempts. All four component processes and both attempts are recorded honestly.

No native branch, controller, gate, provider original, accepted object pool or resource limit was changed. Root retains all activation and original-custody work.
