{
  "schema": "p196-r58-returned-fifth-quantifier-readback-v1",
  "status": "READBACK_ONLY_NO_NEW_PROOF",
  "source_commit": "dd191d71aa18160c79bce2d99d4d188bd0932f8c",
  "source_path": "research/checkpoints/serotine62-odd-cut-periodization/separation_hosted/sources/P196/UniformSixRelaxationProbe/ReturnedFifthPhysicalSeparation.lean.txt",
  "git_blob": "b6bc485ece063a0a8af2cf499f508362e5c769ab",
  "bytes": 4167,
  "sha256": "fa718803b55e835e09567e0fe13c9392bd7a1edc06a0f3415966e85bf437b560",
  "anchors": {
    "PhysicalObservedPrefix": 37,
    "observed_wb_not_physical": 48,
    "coherent_fifth_without_physical_match": 78
  },
  "owner": "researcher62",
  "coordination": "Serotine2895; source header Serotine1483 / issue481 comment8044396737",
  "quantifier_scope": "Negative theorem quantifies over arbitrary M,E,K and fixes only observed w,b through time9. It does not select v,k,n,j,z,x or any hidden fourth/fifth lift.",
  "exact_assumptions": [
    "Fields.Laws E M 10",
    "K + 5 < M",
    "forall t <= 9, origin t + 4 <= K",
    "forall t <= 9, Fields.column E t K = w t",
    "forall t <= 9, Fields.inlet E t K = b t"
  ],
  "proof_dependency": "EvenEightSixteenLowOne.no_even_eight_sixteen_seven at t=2,c=K+1",
  "entries_actually_used": {
    "w": [
      2,
      3,
      4,
      5,
      6,
      7,
      8,
      9
    ],
    "b": [
      3,
      4,
      5,
      6,
      7,
      8
    ]
  },
  "remaining_scope": "This concerns nonrealizability of the fixed observed cycle under the stated finite margins; the theorem has no premise identifying those observations with the actual196 orbit.",
  "verification_qualification": "The source itself states source-only pending its own verification. This readback inspects no native acceptance receipt for this module and claims no new Lean verification.",
  "direction_stopped": true,
  "reason": "Universal hidden-lift exclusion is already in researcher62's exact source; a new proof would duplicate its scope.",
  "new_native_execution": false
}
