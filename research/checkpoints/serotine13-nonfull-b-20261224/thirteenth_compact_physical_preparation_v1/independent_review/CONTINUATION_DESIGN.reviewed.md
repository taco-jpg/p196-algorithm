# Physical continuation with bounded memory — design only

No conversion, transition generation, residue expansion, inverse query, orbit evaluation, or Lean process has been executed for this design.

## Exact retained restart

Input commit: `064ce0b3593c70795a014b17b57978b7389e6d17`. The retained graph has 169933 nodes and 266304 edges. Completed source IDs are exactly 0 through 117025; the FIFO frontier is exactly 117026 through 169932. The next source is 117026. There is no pending child list, physical interruption, or unfinished centre job. All existing centre flags are complete. The five closing nodes are 34834, 34862, 34900, 34932, and 169932.

The original twelve-port snapshot `52d1d1fd375e72ed7f83f8e040907f2aa5ea147b` supplies 47295 nodes, 75124 edges, and 32896 completed sources. The subsequent cache contains 905 complete distinct answers: 895 empty answers and ten nonempty answers containing 96 output rows. Empty answers are retained explicitly and tested by key membership.

`resume_metadata_review.json` binds the actual retained inputs. Scalar fields in the 905 cached keys were checked. All thirteen-port nodes have not yet been loaded or validated. The killed cap24 attempt `9be11503ce561293ceea7634035ce4d383b867ce` has unknown unretained progress; no claim of avoiding repetition of that lost work is made.

## Lossless representation and restoration

Stream one gzip JSON record at a time, avoiding simultaneous full JSON and nested-tuple copies. Validate each port before encoding it as one byte:

`h | (lo << 1) | (hi << 2) | (started << 3) | ((delay + 1) << 4)`

Here h, lo, and hi must be 0 or 1, started must be Boolean, and delay must lie in -1 through 9. Append the grammar byte. Thus a thirteen-port node uses 14 bytes and its twelve-port suffix is obtained by dropping the first byte. Every imported record must round-trip exactly before generation is enabled. Unexpected fields stop restoration.

Use a list of these immutable byte keys and one byte-key-to-ID dictionary. Preserve every original ID, edge ordering, and duplicate edge. Store edges in packed integer arrays, centre digit masks in 16 bits, completion flags in bytes, and the FIFO as integer IDs with an explicit head. The initial node-key payload is about 2.4 MB; dictionary and interpreter memory must be measured during the identity-only restoration.

Restore the original completed twelve-port answer table and all 905 subsequent complete answers. A completed original source always uses its saved ordered outputs, including an empty output for an input. Call the original physical generator only for an uncompleted or absent suffix whose exact cache key is missing. Persist each newly completed cache answer before consuming it.

## Bounded generation and durable cursors

Keep the existing physical transition and centre predicates unchanged. Limit optional memoization of the pure original routines, rather than retaining their old 200000-entry nested-tuple caches. Proposed initial limits are nexts=2048, feed=8, and finish_layer=8. Complete persisted component answers are never evicted. Reaching a resource limit causes a checkpoint and stop.

Produce an ordered pending-child file of 16-byte records: target key (14 bytes), input, and output. Persist the full file, source ID, hash, and child cursor before assigning any new node ID or checking a centre. The original branching bound gives at most 19*2*4096 records, below 2.5 MB in this format. Do not create the equivalent nested-tuple list.

Commit small append-only batches containing actual new nodes, edges, parents, depths, component answers, centre masks, frontier updates, completion flags, and cursors. Each batch uses a temporary file, flush/fsync, rename, and directory synchronization, with a hash-linked manifest and sequence number. Node creation, the corresponding edge, and the next-child cursor belong to the same committed batch. A centre job records its node, next digit, and partial mask after each digit; completion is marked only after all ten digits, or the unchanged trivial grammar condition. Mark a source complete only after its entire child list is committed.

Checkpoint at least once per second and at fresh-cache/source milestones. At the end of a bounded window, preserve and publish the full delta, code, exact command, logs, resource measurements, and restart manifest. The immutable base graph remains unchanged. A crash may lose only the explicitly uncommitted batch; its work must not be described as retained or known.

## Scope and proposed resource boundary

The physical loop contains no augmented residue tuples, lifted transition lists, or per-node collections of tuple-state IDs. Qualification remains a separate compact saved-edge calculation. The current 94-node closing core has no walk of length 17, so another threshold-24 or threshold-25 calculation on that unchanged graph is unnecessary. Any later compact residue update must be explicitly bound to the newly retained graph; the old finite-core theorem does not cover new edges.

Proposed process-memory ceiling: 512 MiB, subject to measured identity-only restoration. This is a planned limit, not a measured claim, and an external SIGKILL is not classified as proven out-of-memory. Root must freeze the identity-only restoration and an explicit physical-node/source/wall-time/cache budget before generation begins. The next implementation should use this direct byte-key approach; SQLite is unnecessary unless the measured restoration exceeds the agreed bound.
