# Exact DATA reproduction

Extract the full files map, preserving every UTF-8 byte, then run `node reproduce.mjs`.

This reproduces only source construction, complete finite certificate validation and the author report. It does not execute Lean, any native stage, or provider requests. Both current cloud replays are recorded separately. The independent parent reports are authenticated as prior authority, not reexecuted.
