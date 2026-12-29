# Measured low-family repair author packet

Core: `3c708690d61553b4b37f4309fd30f759af3d3cd3`
Actual binding: `abfa501c2e6d80322763c423761659441ecf073b`

The complete input manifest reconstructs 17 ordinary immutable text references (808579 bytes) from 15 bounded parts. The source checker verifies the two exact forward/inverse frames and complete API preservation. The binding checker verifies actual source/audit authority, all eight core leaves, the additive Git change and the unchanged outside tree entries.

Run the supplied pure source/binding checker with:
```sh
node run_returned_runner.cjs /path/to/author_checks
```

The same exported `reproduce(files)` function runs in V8 without Node, filesystem or network access. It invokes neither Lean nor any transcript parser. The Node CLI is supplied but was not executed during authorship.

Current source checks:129/0. Current binding checks:58/0. Whole portable reproduction:237/0, including 50 input/assembly checks. Historical source reviews and accepted proof stages were not replayed. Native acceptance remains pending.
