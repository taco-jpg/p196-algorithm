# Native119 author reproduction

The reviewed executable core is `77c91587f6d053e1a0e923f1506034d53efc221d`; actual identity binding is `a43831f659f18122b47cb652eca9bb2ef3a38098`. The author checker covers exactly five targets, seven complete public/imported types, fifteen future native stages and 119 already accepted import-only providers.

`INPUTS.json` lists 81 complete ordinary Git text references totaling 9,030,531 bytes. Bodies are not duplicated in the packet. Its Git-leaf evidence is explicitly normalized: it retains every blob leaf's path, mode, type, SHA and size while omitting intermediate tree nodes and URL fields. Complete source/data commit metadata and the source prefix path chain are retained.

From a checkout that already contains those immutable Git objects, run:

```sh
node research/checkpoints/actual196-next-five-history-union119-native-preparation/authoring/reproduce.mjs /absolute/path/to/p196-algorithm
```

The wrapper only reads existing Git objects. It performs no fetch, network request, write, Python/Lean invocation, original/parser/receiver action, accepted proof replay or ref mutation. `run_returned_runner.js` is also exported for a caller that supplies the complete referenced texts in memory. The published returned adapter and checker are run against those exact texts before the final receipt is sealed.

The 1,463 current author checks are separate from the 626 initial source checks and 14 documentary binding checks; the counts are not added together. The source helper's two schema/label substitutions and the new SmallFourth object's measured cap are declared in the complete reversible deltas. Root and R134 own independent current control reviews. Root alone may activate after those reviews; this author packet does not claim native acceptance.
