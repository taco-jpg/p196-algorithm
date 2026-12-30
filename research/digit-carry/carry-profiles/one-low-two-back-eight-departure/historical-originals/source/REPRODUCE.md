# Data-only reproduction

Requirements: Node with standard `fs`, `path`, `crypto`, and `url` modules.
No Lean toolchain is invoked.

Run from any working directory:

```sh
node /absolute/path/to/u8_departure/verify_source.mjs
```

The checker loads the complete construction record, regenerates the exact
Lean source and fully expanded audit, binds the three context source pins,
checks the public binder counts and literal helper copies, and evaluates
only the four explicitly supplied arithmetic rows. It writes deterministic
`AUTHOR_CHECKS.json` and `ENDPOINTS.json` in this directory.

The original successful data-only run returned 204 checks and19 findings.
This is author static evidence, not an independent source review or a
Lean/kernel acceptance claim. The earlier Functions runtime was replaced
before an unsaved checker result could be recovered. The final checker and
result were rebuilt from the unchanged local source, audit, construction,
and builder; no lost checker verdict is claimed.

`pack_source.py` rebuilds the complete content-addressed source packet and
its local pin record. The JSON packet includes every source, audit,
context, generator, check, and reproduction input used by this package.
The packet's computed whole Git identity becomes a created identity only
after a successful Git create receipt and exact raw readback.
