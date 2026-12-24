# Pinned checker discovery failure

The first compatibility replay failed during module discovery, before declaration checking. The original object is present, but its overlay symlink resolves outside the sole project search root.

At pinned checker commit `e11f65c651edd58d68ba260015d2bfde5102cd7f`, `main` enumerates `.olean` files 和 calls `searchModuleNameOfFileName` before replay. Lean4v4.19 `moduleNameOfFileName` resolves each file with `IO.FS.realPath` 和 requires its resolved path to lie beneath a search root. An overlay symlink into the separate accepted-import directory therefore yields no module name under the overlay root. This produces the exact reported discovery error.

Both inspected upstream source files match their identities in the original pinned runtime manifest. Checker `Main.lean` is 4,300 B with SHA256 `7d1b069e43b77bf5963a5e32eb6c706ccf22c31693fe16d56c7d7b3ee65477e4`; Lean `src/Lean/Util/Path.lean` is 6,833 B with SHA256 `3f966381e64955d24eba508ccbfe7d931aaba0ce990948f8b447eb47b38a4c98`.

For this compatibility run, which creates no new objects, change the wrapper's project `LEAN_PATH` 和 its recorded value from `object_root` to `import_root`. All seven exact regular originals already live beneath that physical root. Keep both official checker commands, all guards, the selected bytes, 和 the existing resource limits unchanged. No mathematical source change or new compilation is required by this correction.

This diagnosis does not establish mathematical compatibility. The corrected two-replay run still needs actual acceptance. No native run or remote mutation was performed here.

Sources: [pinned checker Main.lean](https://github.com/leanprover/lean4checker/blob/e11f65c651edd58d68ba260015d2bfde5102cd7f/Main.lean), [Lean4v4.19 path semantics](https://github.com/leanprover/lean4/blob/v4.19.0/src/Lean/Util/Path.lean).
