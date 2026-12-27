# Complete thirteen-row local computation

P196 remains UNDECIDED. This packet preserves the actual computation, not a native Lean graph-coverage theorem.

The fixed eleven-growth prefix is 00011000100. Tail01 has an odd-length local centre join exactly for m >= 21. Tail10 has one exactly for m = 17 or m >= 21. All even lengths have zero accepting states. Tail00 and tail11 already have no first-column states, in agreement with the previously accepted growth relation.

Both nonempty cases have 12,190,720 ambient vertices. Exact reverse closure and deterministic reachable frontiers are saved. Tail01 reaches exact period two from m=50; tail10 from m=42. The complete counts and XOR delta certificates preserve every computed frontier from m=4 through detection, rather than inferring a period from acceptance counts. Two ordinary witnesses and their full5 Lean source are published separately at d22f2b0cbd0d34a3088e572a14866c35f9bf9038; that source is uncompiled.

## Recovery

`artifact_index.json` lists every logical payload. If a payload has `.assembly.json`, read its ordered parts, remove exactly one appended LF from each part and concatenate; the descriptor binds the original UTF-8 byte count, SHA256 and Git blob. Parts are ASCII and at most 64,001 bytes.

`reused_dependencies` contains unchanged dependency fixtures needed for replay: nine-row productive graph, the eleven-row neutral table and terminals, the single-row tables, and twelve-row terminal/coaccess data. Their original publications are pinned in dependencies.json. No dependency closure was recomputed for this checkpoint.

Evaluate graph_algorithms.js, initial_and_terminal_algorithms.js, byte_run_encoding.js and witness_algorithms.js in a standard JavaScript runtime. `makeTwelveBitTools`, the compact varint decoder and the thirteen-row functions are the actual executed implementations. Each delta toggles exact vertices relative to the previous frontier of the same parity (m-2); both parity arrays begin all-zero. The p-field is stored as legacy h in delta records. The tail01 coaccess uses a dictionary of 640-hex-character blocks; concatenate dictionary[index[i]] in index order. Tail10 coaccess uses byte-run varints decoded by decodeByteRuns.

The graph uses nine-row edges with current output zero and the saved 13-row extra table. Apply the coaccess mask before advancing. Initial six-column paths output [11,11,0,0,0,0]. For witness extraction the final two common columns output [11,11]; the oldest row has width 2*m+7 and genuine odd midpoint m+3. Its centre is the last common input, and the state before that last column supplies Terminal with that single coefficient. Every central expansion is checked against the same row states and returns [11,11,0,11,11]. No extra post-centre Terminal none equality is imposed.

## Open proof obligations

Provide native Lean coverage for the complete finite graph and exact length recurrence, or derive a smaller invariant certificate. The concrete ordinary histories do not supply entry from the orbit of 196. The existing current31 native cohort is unchanged and does not silently include this new packet. The separate generic midpoint and ordinary-history sources must compile before receiving theorem status.
