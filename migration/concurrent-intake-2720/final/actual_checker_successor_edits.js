{
  "schema": "p196.fixed-ae2f-actual-checker-successor-edits.v1",
  "prior": {
    "bytes": 12730,
    "sha256": "655c9c5800ce89d82a1d12dc57658fc63ca95cef1195a4431b5272a31ffaccb0",
    "git_blob": "23a23f4f473d64d47bc88f8bf8b82c7a86a2c004"
  },
  "edits": [
    {
      "find": "fixed-dfa6",
      "replace": "fixed-ae2f",
      "occurrences": 2,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "\"a43c12f6116b9fa6dac591c49fd08f6891882add\"",
      "replace": "\"c7fad6277908f3430d9898dc4613b2b8ca2947e5\"",
      "occurrences": 1,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "\"6557f58f53e48c17626999eeee69b791094952f8\"",
      "replace": "\"3ab7381c3e6c0883cb4134315395afe5d3a3710c\"",
      "occurrences": 1,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "1959",
      "replace": "2720",
      "occurrences": 5,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "725",
      "replace": "1068",
      "occurrences": 3,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "775",
      "replace": "644",
      "occurrences": 2,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "S.counts.derived_files===70409",
      "replace": "S.counts.derived_files===73129",
      "occurrences": 1,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "68450",
      "replace": "70409",
      "occurrences": 2,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "===1475",
      "replace": "===1556",
      "occurrences": 1,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "===4873",
      "replace": "===7593",
      "occurrences": 1,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "sr.conditions===437",
      "replace": "sr.conditions===580",
      "occurrences": 1,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "sr.source_conditions===27618",
      "replace": "sr.source_conditions===31080",
      "occurrences": 1,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "bp.steps.length===8",
      "replace": "bp.steps.length===11",
      "occurrences": 1,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "A.materialization.next===8",
      "replace": "A.materialization.next===11",
      "occurrences": 1,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "A.materialization.receipts.length===8",
      "replace": "A.materialization.receipts.length===11",
      "occurrences": 1,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "bounds.filter(b=>b.size!==undefined).length===32",
      "replace": "bounds.filter(b=>b.size!==undefined).length===4",
      "occurrences": 1,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "m.whole_blob_get_performed===false&&mi.parts.length===13",
      "replace": "m.whole_blob_get_performed===true&&m.whole_blob_get_complete===true&&eq(m.whole_readback_identity,mi.whole)&&mi.parts.length===15",
      "occurrences": 1,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "derived_files:70409",
      "replace": "derived_files:73129",
      "occurrences": 1,
      "purpose": "Bind exact current candidate, input replay, physical counts and genuine complete manifest custody."
    },
    {
      "find": "yes(eq(A.recovery,S.recovery)&&A.recovery.prior_detached_candidate.commit===\"a168ddcc0b66370105b90138e9105ff24a338719\"&&A.recovery.missing_body_claim===S.recovery.missing_body_claim,\"explicit-recovery-provenance\");\nyes(A.recovery.narrow_successor_change.existing_frozen_aliases===8&&A.recovery.narrow_successor_change.new_frozen_original_destinations_permitted===false,\"narrow-existing-alias-scope\");\n",
      "replace": "yes(eq(A.source_failure_preservation,S.history)&&S.history.old_failures_retained===true&&S.history.no_check_relaxation===true,\"explicit-preserved-source-failure\");\nyes(A.typed_scope.existing_opaque_aliases===1556&&A.typed_scope.existing_before_aliases===27&&A.typed_scope.new_frozen_original_destinations===0&&A.typed_scope.workflow_rebinding===false,\"exact-existing-alias-and-control-scope\");\n",
      "occurrences": 1,
      "purpose": "Bind this interval's preserved strict root-metadata failure and exact alias/control scope; do not repeat the preceding intake's unavailable-router recovery claim."
    },
    {
      "find": "yes(sr.current_native===null&&sr.current_python===null&&sr.refs===0,\"source-reproduction-scope\");",
      "replace": "yes(sr.current_native===null&&sr.current_python===null&&sr.refs===0&&sr.reproduced_outputs===5&&sr.complete_external_reads===140&&eq(sr.source,A.source),\"source-reproduction-scope\");",
      "occurrences": 1,
      "purpose": "Require this exact complete fresh source reproduction, all140 actual external bodies and all five exact outputs."
    }
  ],
  "successor": {
    "bytes": 12886,
    "sha256": "1f2f6db477a659729d69a047b5300ce9f358261d7b75f87c5752ffbbf978d7ec",
    "git_blob": "fca38143c36f4c4d6344a35f33a11a62300f4147"
  },
  "qualification": "All complete provider, raw-tree, recursive-domain, after-entry/size, boundary, full-inverse, protected-root, actual request/ack and commit-parent checks are retained."
}
