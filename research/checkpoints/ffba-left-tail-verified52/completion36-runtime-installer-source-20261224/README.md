# Exact Completion36 runtime installer

This standalone Python program installs the pinned runtime archive into the fresh `/dev/shm/p196-native-runtime36` directory. It writes the exact original manifest and a separate installation receipt to the paths in `contract.json`.

Invocation after the designated owner completes review and blocking syntax validation:

```sh
python3 install_runtime36.py --runtime-zip /absolute/path/to/P196_Completion36_Optional_Runtime_51818078399.zip
```

The complete outer ZIP hash is verified before parsing members. The exact inner manifest and compressed tar pins are checked. Only the exported runtime roots are permitted; every manifest member must appear exactly once. Only `checker` and `checker/.lake` may be implicit directories. All file modes, file digests, relative internal links, installed paths and both executable hashes are verified. The full installed tree is recorded in the receipt.

Extraction uses bounded streams. Links are installed after regular files and directories. No Lean, checker, build, proof, intake, downloader, subprocess, or P196 accepted-object operation is performed by the installer.

Every output path must be fresh. Failure retains partial files and the available failure receipt; no deletion or automatic restart occurs. Installation or receipt failure returns a nonzero exit status.

The exact three-member outer ZIP inventory is derived from the preserved exporter source. It was not newly observed by this author. Any inventory difference is a hard failure on the pinned input.

The author performed 57 V8 source-contract checks. Root reported a full independent source review PASS for current90c; its complete review is published separately by Root. Python AST validation and installation remain pending. The unexecuted initial draft and exact directory-mode refinement are preserved in `history/`.
