{
  "schema": "P196-original17-next65-work-in-progress-v1",
  "status": "SOURCE_ONLY_UNINVOKED_INCOMPLETE_ACTUAL",
  "scope": "Original57 third5/fourth17/fifth16, source55 seventh11 via full ElevenFuture. Corrected seventh55 bound13 remains unchanged.",
  "pure": {
    "git_blob": "42472b6a2d62c8a29c634af44ab5d0d9379e4472",
    "bytes": 3854,
    "sha256": "dafeabd1b041924c76f7d07e1d9068bcb8ae8abc0128cb76f497cc723e9262e8"
  },
  "existing_future": {
    "pure": "0575fa517f7bd1899aa2c2dd682862f77a934dc9",
    "actual": "0eeb9424dd562eb66c9f4af71e9515a462fcf164",
    "api": "fd045ff6706446a736c00efc830c03485778e331",
    "index": "873d0be01e323a91475df17494e139e5a179e756"
  },
  "new_hand_relation": {
    "status": "HAND_DERIVATION_ONLY_NEW_EXTENSION_NOT_EVALUATED_OR_COMPILED",
    "source": "actual65.take5=[5,17,17,7,x], 9<=x<=14; accepted65Clean retained",
    "distinct_carries": {
      "fresh": [
        "E=actual65cut5",
        "F=actual66cut5",
        "G=actual67cut5",
        "H=actual68cut5",
        "K=actual69cut4"
      ],
      "old": [
        "A=actual65cut4=(x+E)/10",
        "actual67cut4=1",
        "actual69cut3=0"
      ]
    },
    "formulas": {
      "U": "x%10+(x+E)%10",
      "V": "(U+1)%10+5+A+(U+F)/10",
      "W": "(V+1)%10+(V+G)%10",
      "X": "W%10+6+2*A+(W+H)/10"
    },
    "rows": {
      "q66": "[11,15,15,15+A,U]",
      "q67": "[11,8,12,12+A,V]",
      "q68": "[3,18,5,6+2*A,W]",
      "q69": "[12,14,11+2*A,X]"
    },
    "gates": [
      "(V+G)/10=1",
      "(X+K)/10=0"
    ],
    "hand_cases": [
      {
        "x": 9,
        "E": 0,
        "G": "free",
        "q69": "[12,14,11,8+G]",
        "note": "G1 forces K0"
      },
      {
        "x": 11,
        "E": 0,
        "G": 1,
        "q69": "[12,14,13,8]"
      },
      {
        "x": 11,
        "E": 1,
        "G": 0,
        "q69": "[12,14,13,9]",
        "K": 0
      },
      {
        "x": 13,
        "E": 1,
        "G": 1,
        "q69": "[12,14,13,9]",
        "K": 0
      }
    ],
    "free": [
      "F",
      "H"
    ],
    "incoming_effect": "ElevenFuture late selection then fixes actual63cut6=0 in all three original source61 arms; original57 fourth17/fifth16 remains conditional on r55seven11.",
    "ownership": "frontier original17 actual65 fifth9..14 attachment, not generic65 second13/third7 or Root73 third11",
    "evaluation": false,
    "native": false
  },
  "reuse": {
    "generic69": "8f6b875ef598f2c685a759da2bbe882de1021feb",
    "generic69_pure": "fd2ff5630f610fc65eac939a8ae5a906326a1388",
    "nine_refined": "b7cff8d6346846a67d9214ae417ed40fc04d7d77",
    "twelve_closed": "1e36b9f5d5e63d3d628804ea0be421ebebcbbdba"
  },
  "remaining_branch": {
    "source65": [
      5,
      17,
      17,
      7,
      11
    ],
    "cut65five": 0,
    "cut67five": 1,
    "row66": [
      11,
      15,
      15,
      16,
      2
    ],
    "row67": [
      11,
      8,
      12,
      13,
      9
    ],
    "row68": [
      3,
      18,
      5,
      8,
      0
    ],
    "row69": [
      12,
      14,
      13,
      8
    ],
    "generic69_forces": "actual69cut4=1",
    "new_obstruction": "Width6 already derived in ElevenFuture. Actual66 sixth u≤18. Fresh66..68cut6 f/g/h separate. Shifted66 gives v67=u%10+(2+(u+f)/10)%10≤12. SAME67cut5one gives v9..12, hence next w68=(v+1)%10+(v+g)%10≤6. H68cut5zero; moving68 gives69fifth=w≤6. Independent69cut5≤1 contradicts69cut4one. Can start from actual66, avoiding an extra65 sixth extraction.",
    "bounded_peer": "Semantic agreed with displayed same-row quotient and moving68 ports; no full source or compiler claim."
  },
  "next_steps": [
    "Actual generic65 five-column profile retains complete acceptedClean and all actual65..68cut5 plus69cut4.",
    "Reuse generic69 FinalPort to remove69third11/fourth8or9; reuse nine_refined plus twelve_closed for69third13/fourth9.",
    "Attach three-edge66→69 bound to remaining69third13/fourth8, using original internally derived width6.",
    "Thin original17 caller excludes only r55eleven branch and retains full r55thirteen/carryzero residual."
  ],
  "author_actions": {
    "finite_evaluation": false,
    "native": false,
    "controller_execution": false,
    "ref_mutation": false
  }
}
