# Compact physical continuation

This packet changes storage and interruption handling for the already defined thirteen-row product. The original physical transition, grammar, and odd-centre routines are copied without changing their mathematical bodies. Their exact bytes and the accepted Lean specification are pinned in `driver_pins.json`.

The retained immutable input is commit `064ce0b3593c70795a014b17b57978b7389e6d17`. It contains 169933 physical nodes, 266304 edges, 117026 completed sources, and 52907 queued sources. The next source is 117026. The old twelve-row completed graph and 905 additional complete component answers remain authoritative, including 895 empty answers. The absence of an edge is treated as an empty answer only for a completed source with grammar at least four, where all inputs zero through eighteen were covered.

The identity-only conversion ran once and passed with exit zero, 7.135 seconds wall time and 53048 KiB peak RSS. Every full node, edge, and complete cache answer round-tripped exactly, preserving IDs, order, duplicate edges, parents, depths, centre flags, and FIFO state. No physical helper was imported during that conversion. Its source, command, logs, and receipt remain unchanged. A subsequent explicit directory synchronization was recorded separately; the data conversion was not repeated.

The proposed first physical window is limited to 5000 newly completed sources, 250000 total nodes, 400000 total edges, twenty algorithm seconds, and a 512 MiB process address-space limit. It creates no augmented residue tuple states. It saves complete pending children before node assignment and records a new node, edge, child cursor, and initial centre job in one committed batch. Completed fresh component answers are persisted before use; their full payloads need not remain resident in memory.

The immutable graph is still open. Its separately checked saved closing core has maximum path length sixteen; that fact does not cover new edges. Neither this storage conversion nor a bounded physical continuation is a proof of the conjecture or a claim of actual orbit membership. A full physical closure would require complete frontier exhaustion and a separate Lean certificate. The previously killed cap24 attempt had unknown unretained progress, which is not reported as zero or as work guaranteed never to be repeated.

Native Lean processes, inverse queries, and numeric orbit evaluations in this packet: zero. Physical generation remains pending the frozen driver's source review and explicit execution authorization.
