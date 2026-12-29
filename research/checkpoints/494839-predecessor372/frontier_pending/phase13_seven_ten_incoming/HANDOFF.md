{
  "schema": "p196.source-handoff.v1",
  "task": "Original low13 fifth7/sixth10 incoming source profile and internal width8",
  "logical_root": "frontier_pending/phase13_seven_ten_incoming",
  "status": "SOURCE_ONLY_UNINVOKED",
  "source_subjects": [
    {
      "key": "pure",
      "module": "P196.W20ScalarT240.Terminal13SevenTenIncomingAlgebra",
      "path": "source/P196/W20ScalarT240/Terminal13SevenTenIncomingAlgebra.lean",
      "git_blob": "ae8b97e059948773407062c937c4b08d2d669169",
      "bytes": 2348,
      "sha256": "d5fcab28c4b1794a372a9384d6ac011946eb37f701d783f8cc29bfcdec0467bd",
      "status": "SOURCE_ONLY_UNINVOKED",
      "remote_full_readback": true,
      "audits": [
        "#print axioms image7_value",
        "#print axioms sixth10_seventh_source",
        "#print axioms reflected_bounds",
        "#print axioms image7_bounds"
      ]
    },
    {
      "key": "actual",
      "module": "P196.W20ScalarT240.Terminal13SevenTenIncomingActual",
      "path": "source/P196/W20ScalarT240/Terminal13SevenTenIncomingActual.lean",
      "git_blob": "c460ae2b479f53bd6ae4fa63084ad85cc4feec54",
      "bytes": 12133,
      "sha256": "284271782af5d92c92f4db5739405a078e72fb4de54b8104af7e8154d64ddec5",
      "status": "SOURCE_ONLY_UNINVOKED",
      "remote_full_readback": true,
      "audits": [
        "#print axioms caps_low11_phase13_seven_ten_source_seven",
        "#print axioms caps_low11_phase13_seven_ten_incoming_profile",
        "#print axioms caps_low11_phase13_seven_ten_width_eight",
        "#print axioms caps_low11_phase13_seven_ten_incoming_seventh",
        "#print axioms caps_low11_phase13_seven_ten_seventh_bounds"
      ]
    }
  ],
  "complete_api": {
    "git_blob": "3a0d8e4c7a42f0e6a4bac8e263ff63bae8b4cd34",
    "bytes": 214857,
    "sha256": "4cca0766fa6f4f891f95de7056dc3fb733f07ec9203149a56bce347548aae8e5"
  },
  "scope": {
    "git_blob": "a38200825bff3b6bd1be51269ee8e5b65d274b15",
    "bytes": 14608,
    "sha256": "4c82093618a203abaa236c8888df662fce8310655f88bf7879846805d72ce7fa"
  },
  "static_review": {
    "git_blob": "ddfa5149eb189a6dbd93955734fd12da267821ea",
    "bytes": 12674,
    "sha256": "281339b7a28288454ea5188182e76e77c2d85bea52e31a5a9c22a3079908039a"
  },
  "index": {
    "git_blob": "ddacc941e7e0562cc4fae46e4d3db35d342f82b8",
    "bytes": 5307,
    "sha256": "0d9419b7da72d99d0d278f105776236da779e04f7475258637ad63513b250fe7"
  },
  "readme": {
    "git_blob": "431d06a00ed7f2809a923ebcfe3d9742a171d3d5",
    "bytes": 2404,
    "sha256": "7037d49c9acb4cd0f8e8eae184ce50415936033e03c5c235afeb006d6f47d6bc"
  },
  "source_owner": "/root/frontier_audit",
  "native_owner": "/root",
  "ordered_new_source_count": 2,
  "accepted_cone_count": 224,
  "ordered_audit_counts": [
    4,
    5
  ],
  "original_caller": "    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)\n    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])\n    (hfifth : (rows.getD (base+13) []).getD 4 0=7)\n    (hsixth : (rows.getD (base+13) []).getD 5 0=10)",
  "result": "Actual12seventh=6+9*actual12cut6; width>=8; actual13seventh in[5,16]. Complete actual12/13 histories and cut6/7/8 are retained.",
  "independence": "Only accepted providers are used. The pending SevenTenFuture pair is not imported.",
  "acceptance": "None; both current exact subjects are uninvoked.",
  "sources_or_tests_replayed": 0
}
