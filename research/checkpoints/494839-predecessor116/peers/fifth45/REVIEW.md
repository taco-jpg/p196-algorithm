{
  "schema": "p196.494839.phase45-fifth-independent-review.v1",
  "status": "PASS_SOURCE_MATH_API_DATA_ONLY_UNCOMPILED_UNREPLAYED",
  "subjects": {
    "finite": {
      "git_blob": "f744845a513d4fdcfa6a2015d5c567624b03afee",
      "bytes": 17715,
      "sha256": "5a166698e1678a1559275d095d6ef30729344eb81de3e8f46f9fd3903feeaa5a"
    },
    "actual": {
      "git_blob": "ec6e7f74c96eb2852f4f29956d948352a6201603",
      "bytes": 15162,
      "sha256": "cdbbaf3a8633b188060e88a1f5b3726199c1a5f00f4bfca6182f93d866995a6e"
    }
  },
  "comparison": {
    "git_blob": "ec11288165edb87b364358517f25234df4e9c5a7",
    "bytes": 302868,
    "sha256": "d2892c7630decbdb3834fa81b223775ece63338fb9e7edce278940f2c1597b69"
  },
  "scope": {
    "finite_definitions": 20,
    "finite_theorems": 10,
    "actual_public_theorems": 3,
    "complete_declarations": 33,
    "called_api_records": 14,
    "dependency_source_files": 11,
    "labeled_trees": 171,
    "retained_rows": 401,
    "saved_edges": 553,
    "actual_transitions": 8
  },
  "findings": [
    {
      "topic": "Width",
      "result": "Original caps and the four-cell phase45 prefix imply width at least5: width4 would equate the last coefficient14 with scalar45/125/205 values10/4/16."
    },
    {
      "topic": "Source fifth coefficient",
      "result": "The actual fifth coefficient selects Fin19 through the original phase45 partial-edge coefficient bound. No extra fifth coefficient or width premise is assumed."
    },
    {
      "topic": "Transitions",
      "result": "All eight original phase45..52 transitions preserve the actual omitted-suffix carry. Prefix lengths are5 through48,4 through52,3 at53; actual head and terminal guards are supplied at every target."
    },
    {
      "topic": "Phase53",
      "result": "The same actual target has the accepted pair-domain condition and the previously reviewed phase45-twelve-fourteen third-not-six condition. The finite final profile then yields the seven pairs and labeled fifth restrictions."
    },
    {
      "topic": "Scope",
      "result": "The generic endpoint requires only caps, b in0/80/160, and Q45.take4=[4,5,12,14]. The original LOW/N12 wrapper retains width11 and all original carry/prefix/later guards via Survivor34180."
    },
    {
      "topic": "Concrete fixes",
      "result": "Only take_succ_getD and partial_bounds are qualified to their exact public LowCoreSupport namespace. Both complete inverses and all three unchanged theorem types were verified."
    },
    {
      "topic": "Data provenance",
      "result": "All171 literal trees and401 rows match retained2135 in order.553 saved edge records match their stored source/target sets and binary carry labels. No transitions were recomputed."
    }
  ],
  "history": {
    "original_actual": {
      "git_blob": "a2a88dc2419f6fdfc6eaa7fe3aac16f3adcca52e",
      "bytes": 15078,
      "sha256": "0517dd947a55aaca43386a47f2f704d3dc406046077708e777b215b033930a40"
    },
    "first_successor": {
      "git_blob": "effcd1308ff1fee558dd256291a9923e8a980f1d",
      "bytes": 15120,
      "sha256": "ff2d26c708b7588341752a15bd28ef12810273f180c0265f6d7e767ab27c1162"
    },
    "first_inverse": {
      "git_blob": "0d659038d555e34dc7c741ac3549775264921422",
      "bytes": 693,
      "sha256": "c699eea2dc2c035d5449f8ba455693ed3a60661a517a7421a044993622fa7614"
    },
    "second_inverse": {
      "git_blob": "d463bd4c3c98726f5858ec8ae2cd08546434eb87",
      "bytes": 605,
      "sha256": "0b6c40b98dbb5d333a3c0d0c1dac9f97ef4320529854433be1395220f0de8a24"
    }
  },
  "remaining_blockers": [],
  "qualification": [
    "This peer is source/API/data correspondence, not a Lean compile.",
    "The source-only predecessor cuts and original composition retain their individual uncompiled or unknown status.",
    "The diagnostic program was read; its recorded transitions were not recomputed."
  ],
  "actions": {
    "subject_lean_invocations": 0,
    "transition_evaluations": 0,
    "census_runs": 0,
    "old_payload_reads": 0,
    "dependency_compiles": 0,
    "ref_updates": 0
  }
}
