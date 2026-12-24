# native009 checker discovery review

Status: **source-level cause identified; correction unexecuted**. Reviewer performed source, receipt, filesystem-metadata 和 hash reads only. No Lean, checker, native probe, graph query, or numerical classification was run.

## Finding

The official checker failed before kernel replay. Its `main` enumerates `.olean` paths, derives module names with `searchModuleNameOfFileName`, then throws the observed error when none matches the target. Lean's `moduleNameOfFileName` first calls `IO.FS.realPath`; it subsequently requires that resolved path to be beneath an active search root. `walkDir` includes the symlink, so enumeration omission is not the cause.

The isolated Algebra target is a symlink into the protected workspace. Resolving it removes its `/tmp/.../lean_env` spelling. The resulting workspace path lies outside both the isolated `LEAN_PATH` 和 the builtin `lib/lean` root. Each containment check fails, `searchModuleNameOfFileName` returns `none`, 和 `main` throws `Could not find any oleans for: P196.NeutralNineCap.TransparentFourthSccCountAlgebra`. `replayFromImports` is never reached.

The actual target bytes remain SHA256 `b18fc669690045aadf209512f5e107828d762fa5bfaa6631e5e96aee556dca4d`. Replay exit 1 occurred after 0.063815145 seconds; the entire bundle ended after 0.351901903 seconds. All later stages were unlaunched. This evidence does not reject the theorem or its proof.

## Minimal correction

In a fresh run, materialize only the reused Algebra target `.olean` as a regular byte-for-byte copy at its isolated module-relative path. Verify the same protected object hash. Reuse the existing successful Algebra build; keep dependency symlinks, checker binary/arguments, source/object pins, limits, first-failure handling 和 immutable native009 evidence. Count 和 Cycle builds already create regular isolated target objects.

Search-path expansion, Algebra recompilation 和 checker modification are unnecessary. `--fresh` cannot fix this failure because its branch follows the same target discovery loop. A corrected replay is still required; none was performed in this review.

## Exact source references

| File | Function | SHA256 |
|---|---|---|
| `/workspace/scratch/aaec22e94ece/lean4checker/Main.lean` | `main` | `7d1b069e43b77bf5963a5e32eb6c706ccf22c31693fe16d56c7d7b3ee65477e4` |
| `/workspace/scratch/41adaf5a294f/toolchains/lean-4.19.0-linux/src/lean/Lean/Util/Path.lean` | `SearchPath.findAllWithExt; moduleNameOfFileName; searchModuleNameOfFileName` | `3f966381e64955d24eba508ccbfe7d931aaba0ce990948f8b447eb47b38a4c98` |
| `/workspace/scratch/41adaf5a294f/toolchains/lean-4.19.0-linux/src/lean/Init/System/IO.lean` | `System.FilePath.walkDir` | `f1f76ef61e3dd36d885e371121bdd7629336230befbe4215f9aafa3098836635` |

The companion JSON records controller/plan pins, replay/bundle receipt hashes, exact target paths, source locations 和 review limits. Prior static reviews remain unchanged; this report records the newly exposed materialization compatibility defect.
