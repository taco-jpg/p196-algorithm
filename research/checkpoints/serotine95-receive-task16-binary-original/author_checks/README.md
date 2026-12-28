# Reproduce the current Task16 receiver source and custody checks

Source authority is15e9c46605993eb726b2900c5f449265e07c95a2. The additive identity binding is7d6cecfdfabef2f0e084f11ad43690d02dc82ff6. Both are unarmed; two distinct non-author current controls remain required.

INPUTS.json lists35 complete ordinary UTF8 GitHub references totaling1258384 bytes. Materialize each exact commit/path body under author_checks/inputs/<reference key>, preserving all bytes. None is an original terminal, archive or opaque object. All35 complete bodies were already held and individually authenticated by this author.

From the checkpoint directory run:

```sh
node author_checks/reproduce.mjs
```

The MJS loads every complete input and five pinned scripts. It validates all hashes before rerunning the current source checker and actual-publication binding checks. The in-memory adapter run_returned_runner.js executes the same complete returned MJS body with only node:fs.readFileSync substituted by the complete retained-file map. No receiver, validator-on-originals, original parser, Lean process or network is invoked.

Current result408/0 comprises source312 plus96 complete-reference/script/actual-binding checks. The source-core published27 binding checks are separately attributed. These are source/control preparation checks, not an independent review and not a receiving execution. No accepted proof is rebuilt or replayed.

The entire validator is literal to Native117 final83bcc, and the entire current original NativeGate.stage is literal to executable65194. The16 receiver and2 workflow frames are reversible over complete files. Both3*len(verified) expressions remain unchanged; only the batch literal is3. The current exact original whitelist contains run52229843513/artifact18023991399 only.

Reviewer reports must use schema p196-one-bundle-task16-binary-receiver-control-review-v1, bind current source15e9 and the complete receiver/validator/workflow/prepared-plan SHA256 values, and use two distinct identities excluding V1 /root/v1_minimal_review. Their immutable paths must lie below this checkpoint's control-reviews directory. Root alone may later bind the six activation fields and invoke receiving.
