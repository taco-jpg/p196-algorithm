{
  "schema": "p196.source-handoff.v1",
  "logical_root": "frontier_pending/phase13_seven_ten_thirteen_next",
  "status": "SOURCE_ONLY_UNINVOKED",
  "index": {
    "git_blob": "d7b16f4b2b139fc1b857b943a97c8fcba628d5a7",
    "bytes": 8783,
    "sha256": "eceb8fbd0823cb477d8cc22b0b3a0d158b83b4bc29d8b7e1ff362557ab90f0d3"
  },
  "api": {
    "git_blob": "2ea89180b271efe5ae58e48d841d43e490ae7084",
    "bytes": 503404,
    "sha256": "e0e4ad014f1fcb275408124427eb825d378fac8d831d0928b57a2f8058ec99ce"
  },
  "scope": {
    "git_blob": "aacb626e4a17c8036511cce070ded571a7094cee",
    "bytes": 21339,
    "sha256": "9b5f8d9dc583471fded3f7bb1b11b7414625ed231395532af11fba8e8534782e"
  },
  "review": {
    "git_blob": "31fc089297009f65817c40370132b05710027aa2",
    "bytes": 28121,
    "sha256": "c2bfc218f2858593a79aedb6cb63274eb8e1fb368f18298bff341472b6ab5d13"
  },
  "subjects": [
    {
      "key": "pure",
      "module": "P196.W20ScalarT240.Terminal13SevenTenThirteenNextAlgebra",
      "path": "source/P196/W20ScalarT240/Terminal13SevenTenThirteenNextAlgebra.lean",
      "git_blob": "b363eeae34dcda603adf24fbfb034d039de0ebcf",
      "bytes": 6000,
      "sha256": "918b50c11079dc1886088cf9802a02f570bac8dc4d9d2edbce4bda8a5f1d9529",
      "status": "SOURCE_ONLY_UNINVOKED",
      "remote_full_readback": true,
      "audits": [
        "#print axioms row15_scalar",
        "#print axioms source_certificate",
        "#print axioms early_certificate",
        "#print axioms remove_dual",
        "#print axioms source_values",
        "#print axioms late_trace",
        "#print axioms late_old_carries",
        "#print axioms late_select",
        "#print axioms next_values"
      ]
    },
    {
      "key": "actual",
      "module": "P196.W20ScalarT240.Terminal13SevenTenThirteenNextActual",
      "path": "source/P196/W20ScalarT240/Terminal13SevenTenThirteenNextActual.lean",
      "git_blob": "801dfc365fa70fbc21e8c93246d4f194424211c5",
      "bytes": 25575,
      "sha256": "9093d6246c5dcc0be7e192aee911b2465368454b47239f2a430a88515c7993db",
      "status": "SOURCE_ONLY_UNINVOKED",
      "remote_full_readback": true,
      "audits": [
        "#print axioms caps_low11_phase13_seven_ten_thirteen_next_profile",
        "#print axioms caps_low11_phase13_seven_ten_thirteen_next_values",
        "#print axioms caps_low11_phase13_seven_ten_thirteen_next_carries",
        "#print axioms caps_low11_phase13_seven_ten_thirteen_return"
      ]
    }
  ],
  "original_caller": "    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)\n    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])\n    (hfifth : (rows.getD (base+13) []).getD 4 0=7)\n    (hsixth : (rows.getD (base+13) []).getD 5 0=10)",
  "conditional_branch": "Actual13cut6zero,actual15cut6zero,actual17sixth13.",
  "public_theorems": [
    "W20ScalarT240.Terminal13SevenTenThirteenNext.caps_low11_phase13_seven_ten_thirteen_next_profile",
    "W20ScalarT240.Terminal13SevenTenThirteenNext.caps_low11_phase13_seven_ten_thirteen_next_values",
    "W20ScalarT240.Terminal13SevenTenThirteenNext.caps_low11_phase13_seven_ten_thirteen_next_carries",
    "W20ScalarT240.Terminal13SevenTenThirteenNext.caps_low11_phase13_seven_ten_thirteen_return"
  ],
  "summary": "Next original column removes seventeenth-row seventh16 by the SAME shifted14 dual trap. Seventh17 is17/18; actual18/19/20cut6 are1; actual21cut5 is0; full five21-sixth cases remain; actual25.take4=[8,12,14,13].",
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
    },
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
      ],
      "store_prefix": "seven_ten_low_low"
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
      ],
      "store_prefix": "seven_ten_low_low"
    }
  ],
  "native_owner": "/root",
  "accepted_replays": 0,
  "author_native_invocations": 0,
  "numerical_queries": 0
}
