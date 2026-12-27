# Bounded author DATA reproduction

Run only the included author DATA verifier. Do not execute any project source, project helper, controller, Lean command, model or native process.

The input root is this exact packet. AUTHOR_DATA_INPUT_RECIPE.json lists every complete text needed by the author checker, in deterministic order. The 120 retained historical identities are represented by authority/PRIOR_COMPLETE_BINDINGS.json and the current maps; the recipe does not claim to fetch or reread omitted historical full texts.

With Node available:
```
node author/REPRODUCE_DATA.mjs /absolute/path/to/this/packet
```

The wrapper reads the listed files, evaluates only AUTHOR_HASH_HELPERS.js and AUTHOR_DATA_CHECKER.js, then calls verifyEighteenthCasePacket(files, H), where H contains fingerprint, canon and utf8. It compares the resulting report with AUTHOR_DATA_CHECKS.json and prints counts. It does not write or change the packet, invoke a shell, import the project, or make network requests.

The checker verifies complete source/audit types, the exact inherited full conclusion, private-copy/header/API bindings, exact graph and admission records, both ownership snapshots, all current known whole texts and every retained historical identity. These are DATA checks. They do not establish Lean elaboration, kernel acceptance, independent review or native success.
