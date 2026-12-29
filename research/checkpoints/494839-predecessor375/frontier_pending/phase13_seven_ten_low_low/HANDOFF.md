{
  "schema": "p196.source-handoff.v1",
  "logical_root": "frontier_pending/phase13_seven_ten_low_low",
  "status": "SOURCE_ONLY_UNINVOKED",
  "index": {
    "git_blob": "bc9af610766c1b2ad8a80550682f71bd255a42c2",
    "bytes": 11123,
    "sha256": "46b91f85c750688d8a85f605d72d0c73958f14c26c5ab8f3ac9faf124a7670aa"
  },
  "api": {
    "git_blob": "62c92bb94a890677f4815287c2c54f078d43a716",
    "bytes": 597870,
    "sha256": "9c4d2df96b31d9a999e19eee65a83fdf31fc38874ee7174238b8bef358357d3d"
  },
  "scope": {
    "git_blob": "9277f1a3077df81f7f68a42b93bfbd749efaf132",
    "bytes": 19858,
    "sha256": "bbc3c36e0001753a57a736d7b60e47fd9538b594dd730a88f1dc3bee6cc626de"
  },
  "review": {
    "git_blob": "bb107c9c2319136bd43527c0a1ac1e1e85bbeb86",
    "bytes": 30423,
    "sha256": "2f3fda5768d3a25a9a2f7e2437057e1d0302a103c0daea74ce3d14e6efd05273"
  },
  "correction": {
    "git_blob": "353c122dae28112ecc7083ef21fd7eaf9dbe54e4",
    "bytes": 1361,
    "sha256": "d5db116b298b4025ca76730cc2125f94551898ba6a5b9f8b65758ed9e6d2a8f2"
  },
  "subjects": [
    {
      "key": "pure",
      "module": "P196.W20ScalarT240.Terminal13SevenTenLowLowAlgebra",
      "path": "source/P196/W20ScalarT240/Terminal13SevenTenLowLowAlgebra.lean",
      "git_blob": "475d029bb44100b83175f24e388e44481c12c5fb",
      "bytes": 6449,
      "sha256": "6a6619a394bbabaef2062725fbc7e08bebc80990a6d51ca2f65a733c88742799",
      "status": "SOURCE_ONLY_UNINVOKED",
      "remote_full_readback": true,
      "audits": [
        "#print axioms early_certificate",
        "#print axioms source_certificate",
        "#print axioms source_values",
        "#print axioms thirteen_source",
        "#print axioms seventh_reduced_ports",
        "#print axioms thirteen_trace",
        "#print axioms thirteen_select",
        "#print axioms thirteen_tail",
        "#print axioms withdrawn_offset_counterexample"
      ]
    },
    {
      "key": "actual",
      "module": "P196.W20ScalarT240.Terminal13SevenTenLowLowActual",
      "path": "source/P196/W20ScalarT240/Terminal13SevenTenLowLowActual.lean",
      "git_blob": "69344cbaf1ad76b3d6a8457fbd6ca7bbe0dbbd6f",
      "bytes": 35050,
      "sha256": "d807e8e3e1ff41a36add34ef8b4b1e44ad56c37f01e36269900adc22717e46fe",
      "status": "SOURCE_ONLY_UNINVOKED",
      "remote_full_readback": true,
      "audits": [
        "#print axioms caps_low11_phase13_seven_ten_low_low_profile",
        "#print axioms caps_low11_phase13_seven_ten_low_low_values",
        "#print axioms caps_low11_phase13_seven_ten_thirteen_profile",
        "#print axioms caps_low11_phase13_seven_ten_thirteen_ports"
      ]
    }
  ],
  "original_caller": "    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)\n    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])\n    (hfifth : (rows.getD (base+13) []).getD 4 0=7)\n    (hsixth : (rows.getD (base+13) []).getD 5 0=10)",
  "public_theorems": [
    "W20ScalarT240.Terminal13SevenTenLowLow.caps_low11_phase13_seven_ten_low_low_profile",
    "W20ScalarT240.Terminal13SevenTenLowLow.caps_low11_phase13_seven_ten_low_low_values",
    "W20ScalarT240.Terminal13SevenTenLowLow.caps_low11_phase13_seven_ten_thirteen_profile",
    "W20ScalarT240.Terminal13SevenTenLowLow.caps_low11_phase13_seven_ten_thirteen_ports"
  ],
  "native_owner": "/root",
  "accepted_replays": 0,
  "numerical_queries": 0,
  "author_native_invocations": 0,
  "summary": "Conditional low/low original-sixth10 profile uses accepted17 sixth9/12 exclusions, retains accepted10/11 futures, removes the source13 seventh9 corner by shifted14 low-dead, and retains the full corrected sixth17thirteen continuation with E17=1, I21+G19=1 and Q25fourth11+2G19.",
  "pending_dependencies": [
    {
      "key": "pure",
      "module": "P196.W20ScalarT240.Terminal13SevenTenFutureAlgebra",
      "path": "source/P196/W20ScalarT240/Terminal13SevenTenFutureAlgebra.lean",
      "git_blob": "b7d607cd36a17eec609d597e2b4785a79579cb9e",
      "bytes": 3805,
      "sha256": "7334c01ca3f98ab0241a3eaf9010efa30181e47dfeef9ff7a78d3c40cf2d3be7",
      "status": "SOURCE_ONLY_UNINVOKED",
      "remote_full_readback": true,
      "audits": [
        "#print axioms early_trace",
        "#print axioms late_triples",
        "#print axioms certificate",
        "#print axioms ports_carry",
        "#print axioms ports_values"
      ],
      "store_prefix": "seven_ten"
    },
    {
      "key": "actual",
      "module": "P196.W20ScalarT240.Terminal13SevenTenFutureActual",
      "path": "source/P196/W20ScalarT240/Terminal13SevenTenFutureActual.lean",
      "git_blob": "8f5811e51331e990b3f4c69dffb0e5f5dba3be03",
      "bytes": 16722,
      "sha256": "62c2abbc003f5dcdf5b5e6aff7556d5cbff32d9ec4229371abfd8925648b1615",
      "status": "SOURCE_ONLY_UNINVOKED",
      "remote_full_readback": true,
      "audits": [
        "#print axioms caps_low11_phase13_seven_ten_early_profile",
        "#print axioms caps_phase17_eleven_fourteen_late_profile",
        "#print axioms caps_low11_phase13_seven_ten_profile",
        "#print axioms caps_low11_phase13_seven_ten_ports",
        "#print axioms caps_low11_phase13_seven_ten_carry"
      ],
      "store_prefix": "seven_ten"
    },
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
      ],
      "store_prefix": "seven_ten_incoming"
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
      ],
      "store_prefix": "seven_ten_incoming"
    },
    {
      "key": "pure",
      "module": "P196.W20ScalarT240.Terminal13SevenTenLowHighAlgebra",
      "path": "source/P196/W20ScalarT240/Terminal13SevenTenLowHighAlgebra.lean",
      "git_blob": "cb823759dde4b030b4bce638de25d86a578854a5",
      "bytes": 5415,
      "sha256": "f08a557668ea5e043a84448a689ea18a302e3dc758fd82fb50b09073c1ea7d83",
      "status": "SOURCE_ONLY_UNINVOKED",
      "remote_full_readback": true,
      "audits": [
        "#print axioms early_certificate",
        "#print axioms early_small",
        "#print axioms source_when_five",
        "#print axioms eighth_reduced_ports",
        "#print axioms late_certificate"
      ],
      "store_prefix": "seven_ten_low_high"
    }
  ]
}
