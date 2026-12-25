# Fixed classifier transport-failure inspection

This is a new read-only diagnostic controller, not a case-only reuse of the archival transport. It is inactive and has not run. Its sole network artifact is failure wrapper17859651595:11085 bytes, SHA25614643bfaf4079bd779e908bc2125c28cac2f1aa77ff7724346085757fee519f8.

## Actual access history

The GitHub connector acquired that small failure wrapper once and returned file_00000000002492a7b943cbed3c7c8dcd. No execution environment is available to unpack the materialization. Root confirmed the same limitation. The proposed isolated reader therefore makes one additional acquisition of the failure wrapper only. Its state and request record prior1 plus planned1; the new acquisition count is currently0.

The original38850129-byte native-evidence artifact17855270025 has not been requested by this investigation. Its acquisition state in the failed transport is unknown until genuine RECEIPT.json is read. No terminal job log was reacquired: the exact saved3946c866 original failure record was read and hash-matched.

## Fixed operations

The script performs a read-only Git freeze check, one metadata GET for the fixed failure artifact, one fixed artifact redirect request, and at most four bounded storage redirects with no forwarded Authorization. It validates the complete11085-byte failure ZIP and its exact SHA, then checks exactly three regular flat members: RECEIPT.json, PARTIAL_BLOBS.json, and one log. ZIP CRCs, member sizes and hashes, original transport identity, failed status, genuine null carrier, and the recorded archive/blob fields are checked. Expanded bytes are capped at4MiB and each member at2MiB.

The reader prints the genuine JSON records, exact original member bytes encoded as base64, and the exact small failure ZIP bytes encoded as base64. Root can preserve those original bytes from the one new diagnostic log without another artifact fetch. The output distinguishes reported original-ZIP verification from independent verification by this reader; it does not claim the original proof ZIP or any partial Git blob has been independently rehashed here.

There are no original proof-artifact request paths, Git write APIs, ref mutations, Lean/Lake/checker/provider commands, accepted-proof runs, or automatic recovery. After the actual phase is known, any recovery must receive separate root review. Confirmed existing Git blob identities are preferred to a new original acquisition.

## Activation boundary

Actual controller/template snapshot: 549e6b9ed05f0efe6697a4357e035ac452f35780. The author branch is research/serotine140-classifier-failure-inspection-20261224; the future root-owned diagnostic branch is research/serotine95-classifier-failure-inspection-20261224. REQUEST remains UNFROZEN with activation_base and root_control_review null. The script rejects an unfrozen request before any network access, authenticates the source and root review, and requires a sole-parent activation changing exactly REQUEST plus the unchanged workflow.

The template has read-only contents/actions permissions, one reader invocation,1CPU,256MiB address space,30CPU-seconds and120-second wall time after checkout, with a10-minute outer job cap. Python syntax validation is mandatory in the workflow but has not been executed locally. The44 author checks are static source checks only, not a substitute for independent/root control review or an actual receipt inspection.
