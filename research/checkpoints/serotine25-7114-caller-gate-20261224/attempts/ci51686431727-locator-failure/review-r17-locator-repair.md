# Actual raw7114 Elan locator failure: independent narrow repair review

MINIMAL LOCATOR REPAIR REVIEW PASS for bootstrap4529f61b, control14307f10,
和 workflowc7ef76a2. The prior370-check controller/input review is reused;
no original proof or whole control review was rerun.

The independent read-only script actually completed57 assertions with exit0
in0.10416105300009804 seconds, empty stderr, 和 zero native invocations.

## Genuine original failure

Original e9070c611cc3c861d1876147d9b155e67833fecc/run51686431727/job159774050177
is bound to its complete878305-byte84-member ZIPd228e0cd. The three saved
original controller files 和 all four tooling records/logs match their
original archive members exactly.

The actual Lean4.19 toolchain installation returned0. The subsequent locator
returned1 because it rejected the --toolchain argument to elan which.
Its diagnostic advertised elan which <command>. All27 original inputs had
already been staged, but no target compile/replay/audit receipt or completed
runtime identity existed. This was a tooling failure before target proof work.

## Exact repair 和 supported semantics

The only executable change creates a copy of the subprocess environment
with ELAN_TOOLCHAIN set to the already pinned Lean4.19 selector, then calls
elan which lean using that environment. The existing command helper passes
the supplied environment to subprocess.run. The process-wide environment
is not modified.

Official Elan release v4.1.2, immutable source commit
58e8d545e33641f66dbcbd22c4283109e71757be, supports this path:
[configuration](https://github.com/leanprover/elan/blob/58e8d545e33641f66dbcbd22c4283109e71757be/src/elan/config.rs)
reads the selector environment 和 checks it before directory/default selection;
[the which implementation](https://github.com/leanprover/elan/blob/58e8d545e33641f66dbcbd22c4283109e71757be/src/elan-cli/elan_mode.rs)
uses that configured resolver;
[common initialization](https://github.com/leanprover/elan/blob/58e8d545e33641f66dbcbd22c4283109e71757be/src/elan-cli/common.rs)
constructs the configuration from the environment.
All three complete official source files were actually read 和 hash-bound.
This establishes official support, not a fabricated version report for the
particular Elan executable installed in the failed job.

## Unchanged verification contract

Replacing the exact original locator line by the two new lines reproduces
the complete repaired bootstrap byte-for-byte. Consequently the compiler,
shared-library, version, official checker source/build 和 runtime identity
checks remain unchanged.

The control differs only in the bootstrap file hash/size. The workflow
differs only in its expected control digest. Every other field 和 pinned file
matches, including source592c, full-two audit79d9,27 original imports,
one new module/two endpoints/three proof stages, same-object guards,
one CPU,8GiB 和 combined1200-second proof budget.

The original failure 和 three original files remain preserved alongside the
minimal patch. This review edited no proof source, executable controller,
ledger, active workflow, ref, or dependency. Root10 remains the sole
publisher/activator. The repaired runtime invocation 和 new proof acceptance
are still pending the actual same-route retry.
