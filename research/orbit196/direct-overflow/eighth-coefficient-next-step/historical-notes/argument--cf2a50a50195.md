{
  "schema": "p196.paired-nine-measured-nat-repair-argument.v1",
  "status": "SOURCE_ONLY_UNCOMPILED_PRIVATE_REPAIR",
  "original_source": "e30d2edb784e27ee9a662bd16328ef557ff004ac",
  "measured_compile_log": "99dafcbddfbe0bf6104e7a1ba6f3c148c0b697df",
  "measured_obligations": [
    "growing_paired_nine_advance.sourceHere, original line111",
    "growing_paired_nine_advance.sourceNext, original line117"
  ],
  "snippet": {
    "bytes": 2244,
    "sha256": "5e0ed740c734bf0c11fb07dfee5557f7f401bac222674ad75b5a9129009f25c2",
    "git_blob": "ff4dcb8972003b35d29c9c9c467517c5b85fb874"
  },
  "patch": {
    "bytes": 3916,
    "sha256": "4979e336f65f0dc3c4da4d53baafdd47c2844fe1b20d8b7c848e36ad52b6618a",
    "git_blob": "afd3101289c0e69fe0cb0870256297a9d1845c9a"
  },
  "observation": "The saved omega diagnostics expose ordinary/reflected carries as quotient atoms among physical function terms. The patch isolates the exact existing equations as Nat parameters and explicitly rewrites the predecessor, ordinary carry and reflected bit before omega. This is a source-level normalization repair, not a new premise or a claim about the internal compiler cause.",
  "source_here_argument": [
    "v=2 gives low=0 and v=11 gives low=1 from low=(v+c)/10 and c<=1.",
    "If high=0, reflected=(x+nextHigh)/10=0 and nextHigh>=0 imply x<=9. The rewritten emission9 then forces x=7 in either predecessor branch; ordinary nextLow is0.",
    "If high=1, reflected=(x+nextHigh)/10=1, nextHigh<=1 and x<=18 give9<=x<=18. The rewritten emission excludes x=9 and forces x=16; ordinary nextLow is1."
  ],
  "source_next_argument": [
    "The supplied sourceHere case gives (x,low)=(7,0) or(16,1), retaining the original oldHigh field.",
    "If high=0, the exact next reflected recurrence gives y<=9. The rewritten emission forces y=2 in either case.",
    "If high=1, the same recurrence and lastHigh<=1 give y>=9. Together with y<=18 and the rewritten emission, y=11 follows in either case."
  ],
  "application_bindings": {
    "here_parameters": [
      "g(i-1)",
      "g(i)",
      "carry g(i-1)",
      "carry g i",
      "carry g(K-i)",
      "carry g(K-(i+1))",
      "carry g(i+1)"
    ],
    "here_premises": [
      "previous",
      "gHereBound",
      "lowBeforeBit",
      "highBit",
      "nextHighBit",
      "lowBefore",
      "lowHere",
      "reverseHere",
      "emittedHere"
    ],
    "next_parameters": [
      "g i",
      "carry g(i+1)",
      "carry g(K-i)",
      "g(i+1)",
      "carry g(K-(i+1))",
      "carry g(K-(i+2))"
    ],
    "next_premises": [
      "sourceHere",
      "gNextBound",
      "nextHighBit",
      "lastHighBit",
      "reverseNext",
      "simpa only [nextNine] using emittedNext"
    ]
  },
  "whole_patch_inverse_exact": true,
  "proposed_full_source_identity": {
    "bytes": 8414,
    "sha256": "0d90dbab55e1fe36c21f29d722f1592c7f181264957210e1a9636f348592ee7e",
    "git_blob": "ffb9d481a4a38ec010b4ca9f1a6ea017118062f0"
  },
  "proposed_full_source_selected": false,
  "public_definitions_and_theorem_types_unchanged": true,
  "old_one_zero_cut_advance_proof_unchanged": true,
  "full_and_imported_audits_unchanged": true,
  "owner_of_integration_and_native": "Root",
  "native_calls": 0,
  "inverse_evaluations": 0,
  "scalar_enumerations": 0
}
