# Exact variable-time multiwall recharge

The original finite family P53·9^(15+u)·W51·18^(6k+13)·rev W51·9^(15+v)·comp W51·0^(3k+7) (even) makes 24k+187 genuine safe CompleteSteps, yielding A139·18^(u+6k+48)·M139·0^(v+6k+50)·S139 (true center 2). Independent u,v,k are arbitrary naturals. This increases extreme reserve stock, but the actual caps differ: no infinite return or decimal Lychrel seed is proved.

Original source modules unchanged, including the corrected MultiwallVariableRecharge exact Git blob 87e27f3ba74ead9ea356c56bf2a35c228d9e5426. All five multiwall endpoint modules were independently compiled and officially kernel-replayed using declaration-split modules; monolithic MultiwallRecharge exceeded available memory. All endpoint axioms are standard (propext, Quot.sound where reported). Additional exact stationary P53 and BinaryScalarWall obstructions were independently strictly checked. No sorry/admit/native_decide.

## Replay

Extract base archives in manifest order, then the original delta, SHA-256 f4485438eea52f47434716d2a94b21fcb0ccd2b8b15db14d9ac7501735d57fbd. Verify source hashes; use compileOrder for original modules. For memory-bounded replay extract split-kernel-replay.tar.gz (SHA-256 b0d3b0fdc49483ea3f4c00c8eb11b72ac8f12878d2a4f121c057e9f6205ef16e) into a separate directory; put this directory first on LEAN_PATH, original source/compiled dependencies second. Compile original dependencies excluding the five multiwall endpoints, then split modules in the manifest splitReplay.order, strict Lean 4.19.0 with warnings as errors; use official lean4checker on each compiled split module. The split is for compilation memory only; original declaration bodies preserved.
