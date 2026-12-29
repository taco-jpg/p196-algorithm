{
  "schema": "p196.older-six-nine.actual.author.v1",
  "status": "SOURCE_ONLY_UNCOMPILED",
  "module": "P196.Direct196Nongrowth.Earlier000OlderSixNineActual",
  "endpoint": "actual196_six_nine_odd_third_incoming_grows",
  "source": {
    "bytes": 4551,
    "computed_git_blob": "eb2dbf5bac59dec2f4bf1226d92388c0f506d92a",
    "sha256": "1993e4597c19a4360c260d5e8fb3fdb742e00e87c97014b77aad0ca0b41f161d",
    "git_blob": "eb2dbf5bac59dec2f4bf1226d92388c0f506d92a",
    "readback": "EXACT"
  },
  "audit": {
    "bytes": 973,
    "computed_git_blob": "1b6b04697028174f2d9c9b495c7137e2017c2db7",
    "sha256": "27a950bcb6fd7045bb70e2647a5c990d8c0dbfeff0948f678313211941770675",
    "git_blob": "1b6b04697028174f2d9c9b495c7137e2017c2db7",
    "readback": "EXACT"
  },
  "first_inputs": {
    "bytes": 111920,
    "computed_git_blob": "aacc6f7db71aa0cdbe40b3324b440d17e6eaa247",
    "sha256": "16a8d1c3dfab26f603d0971c3d20114c850a2b15f37b1db2fa2fde3b9006482a",
    "git_blob": "aacc6f7db71aa0cdbe40b3324b440d17e6eaa247",
    "readback": "EXACT"
  },
  "first_intent": {
    "bytes": 1045,
    "computed_git_blob": "ede2105e7e5f8651b3914b70ae20b532b1d03934",
    "sha256": "1d4beea4be5dad3b239f030ee49263929147de410e3474a24f5590600ee32c2e",
    "git_blob": "ede2105e7e5f8651b3914b70ae20b532b1d03934",
    "readback": "EXACT"
  },
  "first_observer": {
    "bytes": 2483,
    "computed_git_blob": "c71e289d19deb3577fdcad36bc3ee783654ab41b",
    "sha256": "a2a21ab7fc287d89f4f88bf48da15700087f09c11e440d3b3e892ccc411acca7",
    "git_blob": "c71e289d19deb3577fdcad36bc3ee783654ab41b",
    "readback": "EXACT"
  },
  "first_result": {
    "bytes": 1805,
    "computed_git_blob": "370540848f796c4f4718f67173de3f1d5cd161e5",
    "sha256": "6acac8d585e560d2dbf7474cdd60e33627305badf4c04e27902cb4f9ca237584",
    "git_blob": "370540848f796c4f4718f67173de3f1d5cd161e5",
    "readback": "EXACT"
  },
  "statement": "For SAME canonical actual196 row d at t, width L>=6, epsilon<=1 and columns [6,9,3+4*epsilon], there exists its SAME canonical predecessor p at t-1, width K, retaining admissibility, K+1=L, K>=5, complete nextWidth and active nextColumns maps, and outgoing carry1. No new age assumption.",
  "proof_review": [
    "Width>=6 supplies positive age through accepted Slice01; accepted previous_columns provides the actual predecessor and complete map.",
    "If predecessor is flat, K=L>=6. Accepted raw inverse sourcea177b083 forces the SAME predecessor's prefix [3,4,11+2*epsilon].",
    "Accepted M203 actual196_three_four_growing_profile bounds that SAME row's third column by10; 11+2*epsilon>=11 contradicts it.",
    "Carry boundedness then forces1 and the exact growing width relation. The public proof uses no omega; five small private scalar helpers and one direct M203 projection isolate arithmetic."
  ],
  "supplier_status": {
    "raw_inverse": {
      "source": "a177b083c78d0ebd1fe2fc36281ad5474d71bfcb",
      "audit": "58eeeb15420c2fbd3d2143e1bb11779ea72c0f5f",
      "peer": "e247f4a7ccfdc94fd9ae3f277b8ebf2cbecdcfa7",
      "status": "SOURCE_ONLY_INDEPENDENTLY_REVIEWED"
    },
    "M203": {
      "source": "2f118738e1a27ec3454ba6c5045d2fac310e36fd",
      "acceptance": "f6ec19ae281fb52bc68ef368e700d94c2a4fd112",
      "object": "b5b2837071c2ebdc31acacd04809589111827f06",
      "status": "HISTORICALLY_ACCEPTED_RAW_OBJECT_ADMISSION_REQUIRED_FOR_NEW_NATIVE_COHORT"
    },
    "slice01": "32676df3481076f8e3f11f38a98de0791e71511c",
    "previous": "0627fd8413ed702cf77112898a4be969d1be6e7b"
  },
  "significance": "This completes the actual incoming-mode component required after the S12 older E=[12,18,6+9*epsilon] row is transferred to its flat parent F. It does not yet supply that E→F transfer, exclude the residual S12 branch, or resolve P196.",
  "remaining_obligations": [
    "Independent review and actual compile/official replay/full imported audit for new raw and actual sources.",
    "Reuse a public accepted output18 inverse supplier for the E→F prefix transfer, preserve the exact same older witnesses and width.",
    "Authenticate accepted M203 object custody for native admission; do not rebuild or reprove M203."
  ],
  "native_invocations": 0,
  "parser_invocations": 0,
  "enumerations": 0,
  "provider_edits": 0
}
