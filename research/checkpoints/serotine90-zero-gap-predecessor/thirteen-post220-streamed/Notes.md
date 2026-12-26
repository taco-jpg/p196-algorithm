# Pending-build durability component after original220

SOURCE ONLY. This component has not executed Python or Lean. The complete hosted consumer, independent peer, actual base binding, collector integration and acceptance path remain unfinished. The specification is deliberately inactive with base_commit:null and controller_integration_complete:false.

## Actual evidence that motivates the change

Original220 ended with outer timeout124 after1800 seconds. DATA226 recovered the exact original822818-byte report fbda3aae5e76bd89cca3566c8419e75109fa6a14: status incomplete, only rules:passed, no saved build result, no requested build module list, no compiler-version or diagnostic fields. Original progress498f7558 records28 copied products. Raw metadata6582ff5e authenticates five complete seven-product sets, including dec2. No failed module can be inferred from this missing evidence.

Unchanged tools/verify.py10fbd2b2 uses subprocess.run(capture_output=True) for lake build. The selected module list and compiler version are only written in memory before that child returns; a timeout can discard them. No instruction here reconstructs those missing bytes.

## Concrete source component

stream_pending_builds.py checks the13 exact sources,5 retained pending sets35 files, the original6535-byte replay ledger and the unchanged canonical verifier. The8 remaining modules are in their existing topological order. A durable STARTED record names each exact requested Lake command before execution. The child writes directly to an owned binary log file through its OS descriptor, avoiding an in-memory subprocess pipe. Signal/deadline handling terminates only the owned process group. Complete raw logs remain on disk, and console stage summaries include exact raw-log identities plus a clearly labeled replacement-decoded tail.

The internal budget1790 seconds and5-second termination grace fit the existing1800-second hosted ceiling; the parent must preserve the existing8GiB cap and serial Lean execution. No time or memory limit is increased.

After successful provisional builds, the component checks all35 retained products and the unchanged replay ledger. It then runs the canonical verifier unchanged with the original changed-source mode and remaining shared time. Cache hits do not count as additional Lean proof builds. The canonical verifier remains responsible for genuine FIRST replay and axiom auditing. The existing20 full imported examples/373 arguments and full301-product preservation gate remain mandatory afterward.

## Required integration before activation

A single reviewed consumer of DATA226 artifact17901178292 must retain the whole original226/220/213/194 chain and authenticate the prior266 accepted products plus these35 pending products. Existing immutable original validators must run in one authenticated live restoration context. The component is not a replacement for that admission.

The future collector must preserve every file under RUNNER_TEMP/serotine90-thirteen-post220-streamed and export the exact progress/stage metadata on failure. It must also retain the whole original archive carrier. The existing13-target full types, source declarations, imports and mathematical statements remain unchanged.

No provider/archive call, branch mutation, official replay-key insertion or mathematical acceptance is performed by this source packet.
