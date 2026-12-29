{
  "schema": "P196_FRONTIER_NINTH_TWELVE_HANDOFF_V1",
  "status": "SOURCE_ONLY_READY_FOR_ROOT_INTAKE_OUTSIDE_NATIVE37",
  "index": {
    "git_blob": "f70fb8d94a63c309a9b2d7a4a00757a14071308b",
    "bytes": 1316,
    "sha256": "1d3821436301b9f7f07574d4507b684fd66840f482734252a1f27651e44b27ba"
  },
  "api": {
    "git_blob": "a454645ae99f25923f0653d4d2baaf46bad89838",
    "bytes": 1184715,
    "sha256": "690477007bc1b7d4cdb6cc54d6b816bb1a8a3247900c03efee04d5833dc557f0"
  },
  "scope": {
    "git_blob": "27ac1190e7dcf4610bd1d28da84e416963d91e1b",
    "bytes": 16239,
    "sha256": "8fb32f43aac8d2d293a069338d92cc6b8556816c4ef35f0dcccc89cdfa76a613"
  },
  "subjects": [
    {
      "key": "pure",
      "module": "P196.W20ScalarT240.Terminal13SevenTenThirteenNinthTwelveClosedAlgebra",
      "path": "source/P196/W20ScalarT240/Terminal13SevenTenThirteenNinthTwelveClosedAlgebra.lean",
      "git_blob": "1432a0afc2ee1ced3e8577a2d2a8e99d4d050510",
      "bytes": 13505,
      "sha256": "6cd260c6d394ae1cbaac88f2e0463a7317342ccf9d9f69488c26eba5661681f6",
      "status": "SOURCE_ONLY_UNINVOKED",
      "imports": [
        "P196.W20ScalarT240.Terminal13SevenTenThirteenNinthFourteenClosedAlgebra"
      ],
      "audits": [
        "ninth_certificate",
        "ninth_lower",
        "incoming_tenth_select",
        "physical_ten_upper",
        "image10_upper",
        "twelve_exit_upper"
      ],
      "remote_full_readback": true
    },
    {
      "key": "actual",
      "module": "P196.W20ScalarT240.Terminal13SevenTenThirteenNinthTwelveClosedActual",
      "path": "source/P196/W20ScalarT240/Terminal13SevenTenThirteenNinthTwelveClosedActual.lean",
      "git_blob": "caa73997874565a69bad652e9e381593c7695038",
      "bytes": 25939,
      "sha256": "c48e459c9366cbcc0b1223819ff0e72be0f03eadc9b3af371fc5afb19d0bf717",
      "status": "SOURCE_ONLY_UNINVOKED",
      "imports": [
        "P196.W20ScalarT240.Terminal13SevenTenThirteenNinthTwelveClosedAlgebra",
        "P196.W20ScalarT240.Terminal13SevenTenThirteenNinthFourteenClosedActual"
      ],
      "audits": [
        "caps_phase17_eighth_ten_ninth_profile",
        "caps_low11_phase13_seven_ten_thirteen_eighth_ten_ninth_profile",
        "caps_low11_phase13_seven_ten_thirteen_ninth_twelve_tenth_upper",
        "caps_phase13_ninth_twelve_tenth_profile",
        "caps_low11_phase13_seven_ten_thirteen_nine_high_ninth_twelve_excluded",
        "caps_low11_phase13_seven_ten_thirteen_ninth_twelve_closed_profile",
        "caps_low11_phase13_seven_ten_thirteen_ninth_twelve_closed_ports"
      ],
      "remote_full_readback": true
    }
  ],
  "result": "Removes actual13 ninth12 under the unchanged original25 nine/high qualifier. The actual17 ninth lower12 conflicts with actual13 incoming/outgoing upper10. Width10 is handled physically, with no new caller width premise. Full W/V prior retained.",
  "native_owner": "/root",
  "author_native_invocations": 0
}
