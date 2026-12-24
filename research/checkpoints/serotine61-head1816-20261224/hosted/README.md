# Isolated hosted gate for the N228Head1816 forward certificate

This package is **prepared, not executed**. It does not prove P196 or claim a
canonical repository gate. The repaired run covers only the nine frozen forward
modules from commit `bb8f2ddbeff8de4cb6f0a2a32e89a9b0904aeca8`, plus reconstruction
of one missing, previously accepted dependency object. No inverse adapter or
later width-four repair is included.

## Frozen mathematical scope

The order is `P196.N228RootPrefix1817.Refresh`, then
`P196.N228Head1816.{Data,Transfer,Certificate0,Certificate1,Certificate2,Certificate3,Certificate4,Certificate5,Opening}`.
Every source is read from its existing checkpoint `.lean.txt` file and checked
against the exact byte length and SHA-256 in `manifest.json`. Sources are
materialized as `.lean` only in the fresh isolated job output directory.

There are 82 new theorem endpoints: three in Transfer, twelve in each of the
six certificate modules, and seven in Opening. Data contains definitions and
zero new theorems; its imported audit imports the module without inventing an
endpoint. Refresh has one old theorem and earns zero new theorem credit. Its
freshly produced object is compared to the original 89,480-byte object with
SHA-256 `2b2d4450213375ce6dbba2d042457decdd7d4dcb2b8b08b8493d1044535507b9`.
Equality or inequality is explicitly recorded. In either case, the actual
produced object must pass official replay and an imported axiom audit. Different
accepted imports or compiler options can change object bytes; historical byte
identity is not silently assumed and is not needed for fresh verification.

## Accepted imports and provenance

`accepted_dependencies.tar.gz` contains 74 exact accepted source/object pairs,
the transitive P196 closure of `P196.N76LiteralBridge.PeriodicAdapter` plus
`P196.N152CarrySeparation.ShortRenewalGate`. Each pair was checked against the
actual read-only ffba donor bytes and the original accepted-213 manifest and
completion receipt at commit `a67a0241560337ff996f8c635a67f29e85d7275f`.
The full original receipts, runtime inventories, Refresh acceptance evidence,
and source checkpoint manifest are retained in the archive. The manifest
enumerates every archive member, source origin, object pin, import, and endpoint.
These 74 dependencies are neither compiled nor replayed in this scoped job.
Their source/object pairs are hardlinked from the preserved dependency intake
into the same real `lean/P196` tree as the targets. Lean resolves the top-level
`P196` package to one root; a second directory containing another `P196` tree
does not provide a reliable fallback for a missing submodule. All watched
accepted-object paths therefore refer to the actual single import tree.

The archive contains no Lean toolchain and no checker binary. The hosted job
downloads the official Lean 4.19.0 Linux archive from its fixed release URL,
checks its 343,842,845-byte size and SHA-256
`6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe`,
then checks the Lean and Lake executable hashes and exact version string.
It fetches official `leanprover/lean4checker` commit
`e11f65c651edd58d68ba260015d2bfde5102cd7f`, checks its source files against the
previous pinned export, and builds only target `lean4checker`. This tool build
does not rebuild any P196 mathematics. The resulting binary's actual hash is
recorded, and the actual binary used is included in the hosted artifact. A
different linker output is not falsely equated to the prior binary hash.

## Acceptance and failure behavior

For each target, the runner performs these sequential stages:

1. Strict Lean compilation, using one thread, warnings as errors, and async
   elaboration disabled.
2. Official lean4checker replay of that actual newly produced object. Source,
   target object, prior objects, dependencies, and tool executable hashes are
   checked before and after the command.
3. A separate Lean file imports that same module and runs `#print axioms` for
   every declared theorem. The resulting endpoint set must match exactly and
   each axiom must belong to `{propext, Classical.choice, Quot.sound}`.

The source policy rejects `sorry`, `admit`, custom axioms, `native_decide`, and
the configured environment/kernel bypass constructs. The policy is an early
guard; independent official replay and imported axiom audit remain required.
The two `LEAN_PATH` roots are the explicit real project import directory and
the official core library directory. Directory symlinks,
stale target objects, extra archive members, changed source pins, and missing
import endpoints cause failure.

Each subprocess stage has a 1,200-second wall timeout and CPU-time limit.
It inherits a single-CPU affinity and joins a dedicated cgroup with one CPU
quota, an 8 GiB aggregate memory ceiling, and swap disabled. A per-process
8 GiB address-space ceiling is an additional guard. Stages are serial.
The controller remains outside the memory-limited group so that an OOM can
be recorded. It uses a 330-minute preservation deadline within a 360-minute
job limit and starts a stage only when its full timeout fits.
The hosted VM runs this isolated controller under `sudo` to permit cgroup-v2
process migration without granting the runner user write access to a common
ancestor cgroup. Only the three GitHub provenance variables are preserved;
the compiler and checker search paths are constructed explicitly.

Command arrays, relevant environment variables, actual start/end times and
exit statuses, stdout/stderr logs, watched hashes, cgroup counters, and partial
module statuses are saved as execution proceeds. A failed stage halts the
sequence. Completed modules retain their individual receipts; an incomplete
module is not accepted. The workflow uploads available artifacts with
`if: always()`, including ordinary failure and controller-handled timeout.
External runner destruction or forced platform cancellation can prevent any
final upload; no local script can guarantee recovery from that event.

## Publication inputs

The parent researcher reviews and publishes this package under
`research/checkpoints/serotine61-head1816-20261224/hosted` on the dedicated branch
`research/serotine61-head1816-hosted`. The YAML draft is installed as
`.github/workflows/serotine61-head1816-hosted.yml`. Existing frozen checkpoint
sources remain at their published paths. This package does not mutate any
active Lean source tree or declare a canonical whole-repository pass.

Files needed remotely are `manifest.json`, `accepted_dependencies.tar.gz`,
`run_gate.py`, `setup_cgroup.py`, `lean_source.py`, `prepare_package.py`, this README,
and the YAML draft. The loose local `provenance` directory is already included
inside the archive and need not be published a second time.

Preparation-only verification command (no Lean process is started):

```sh
python3 run_gate.py --package-dir /path/to/hosted \
  --checkpoint-dir /path/to/checkpoint --preflight-only
```

`prepare_package.py` rebuilds the bundle from exact local donor paths and
existing checkpoint inputs. It does not execute the compiler or checker.
Its local paths are provenance inputs, not a prerequisite for running the
published hosted package.

## Preserved first-run failure

Run `51651849348`, job `159659558711`, reached successful official runtime
installation and checker build. Its first `Refresh` compilation failed before
any mathematical target was accepted because a separate `lean/P196` directory
shadowed the accepted imports stored in `dependencies/P196`. This repair changes
only the import materialization and search path. It preserves the exact frozen
Lean sources and accepted dependency bytes. The prior failure, original command
receipt, and original log are retained alongside `repair_provenance.json`.
No previously accepted mathematical target stage is rerun: the first run
accepted zero targets. The short official checker tool build is repeated in
the fresh hosted environment; it is not a P196 proof rebuild.
