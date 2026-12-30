{
  "schema": "p196-source-handoff-v1",
  "root": "semantic_pending/phase56_six_sixteen_sixteen_seventh",
  "index": {
    "git_blob": "d823553eddb130181a5c370f245bdb67fbcf9150",
    "bytes": 2676,
    "sha256": "a3760d82e1108896a40a361cecca1c999d5c30351547d234722eb48bedc33a20"
  },
  "subjects": [
    {
      "module": "P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhAlgebra",
      "path": "semantic_pending/phase56_six_sixteen_sixteen_seventh/source/P196/W20ScalarT240/Terminal56SixSixteenSixteenSeventhAlgebra.lean",
      "git_blob": "46f7fba9903c3468afb98594bab70521a122a08d",
      "bytes": 9365,
      "sha256": "6ec47e98f9f07de3df3297700781c5142026a53251e6bd724727872c1bfef7b9",
      "status": "SOURCE_ONLY_UNINVOKED",
      "remote_full_readback": true,
      "audits": [
        "W20ScalarT240.Terminal56SixSixteenSixteenSeventh.future_ports",
        "W20ScalarT240.Terminal56SixSixteenSixteenSeventh.incoming_band",
        "W20ScalarT240.Terminal56SixSixteenSixteenSeventh.seventh55_ports",
        "W20ScalarT240.Terminal56SixSixteenSixteenSeventh.sixth58_image",
        "W20ScalarT240.Terminal56SixSixteenSixteenSeventh.sixth54_image",
        "W20ScalarT240.Terminal56SixSixteenSixteenSeventh.seventh54_image",
        "W20ScalarT240.Terminal56SixSixteenSixteenSeventh.seventh55_image",
        "W20ScalarT240.Terminal56SixSixteenSixteenSeventh.middle_preimage",
        "W20ScalarT240.Terminal56SixSixteenSixteenSeventh.outer_eleven",
        "W20ScalarT240.Terminal56SixSixteenSixteenSeventh.outer_sixteen",
        "W20ScalarT240.Terminal56SixSixteenSixteenSeventh.middle_selection",
        "W20ScalarT240.Terminal56SixSixteenSixteenSeventh.selected_values"
      ]
    },
    {
      "module": "P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhActual",
      "path": "semantic_pending/phase56_six_sixteen_sixteen_seventh/source/P196/W20ScalarT240/Terminal56SixSixteenSixteenSeventhActual.lean",
      "git_blob": "f15bc18ad02f6289c623b4766378932dd2a17c75",
      "bytes": 24544,
      "sha256": "08bc6aa6b8cdc81334bad4048125897a42f412b5233a7abf2505173dfde70b0f",
      "status": "SOURCE_ONLY_UNINVOKED",
      "remote_full_readback": true,
      "audits": [
        "W20ScalarT240.Terminal56SixSixteenSixteenSeventh.caps_phase56_six_sixteen_sixteen_seventh_profile",
        "W20ScalarT240.Terminal56SixSixteenSixteenSeventh.caps_phase56_six_sixteen_sixteen_seventh_values",
        "W20ScalarT240.Terminal56SixSixteenSixteenSeventh.caps_phase56_six_sixteen_sixteen_future_values"
      ]
    }
  ],
  "api": {
    "git_blob": "2e88eb8b989837d69af97184918f9cd39c64a02d",
    "bytes": 1079837,
    "sha256": "5fb9c71fbdf1a4334890a3d49612fe57b866ad6ac0a71f2696a7358a06675013"
  },
  "comparison": {
    "git_blob": "c79504ff7dc99991d17c8c160e38a03343976419",
    "bytes": 193897,
    "sha256": "16f02a408f26495af85aea0f902570457d67e8d1e493b798a99060a311fe2c59"
  },
  "projection": {
    "git_blob": "ed20707c08cf87eb088988b7413ba7b97bd31f42",
    "bytes": 11374,
    "sha256": "2d95f44b909f18f6c1eca5fa5b16ea925f6788f73a3f3b479a21c962a790b98a"
  },
  "status": "SOURCE_ONLY_UNINVOKED",
  "counts": {
    "checks": 1491,
    "failures": 0,
    "own": 48,
    "called_or_retained": 151,
    "whole": 36,
    "copied": 10,
    "auxiliary_provider_blocks": 4,
    "audits": 15
  },
  "original_caller": {
    "caps": "capsB width rows=true",
    "base": "base=0 ∨ base=80 ∨ base=160",
    "entry56": "Q56.take3=[14,12,6]",
    "fifth56": "Q56.getD4=16",
    "sixth56": "Q56.getD5=16",
    "additional_width_or_carry_premises": false
  },
  "results": [
    "Actual57 sixth k is9..14; k9 forces actual57cut6one, k14 forces actual57cut6zero.",
    "Actual55 seventh lies in[2,3,5,6,7,8]. The complete source55→56→57 images remain retained.",
    "Outer source53 sixth11 has seventh9/10/11 和 actual54cut6zero.",
    "Outer source53 sixth16 has seventh6or9. Its two fresh suffix cases remain correlated with old54cut6, rather than identifying the inlets.",
    "Middle source53[12,10,5,6,7] has sixth6 和 seventh[1,2,4,5,6,7]. The complete pending middle incoming52 profile is retained."
  ],
  "retained_history": [
    "complete Source.OriginalProfile",
    "complete WidthEight.WidthProfile",
    "complete accepted SixthSource.ActualProfile",
    "actual53/54 prefixes through seventh",
    "actual55/56 seventh prefixes 和57/58 sixth prefixes",
    "full prior57/61/65 future profile inside WidthProfile",
    "middle Root523 ActualProfile with full incoming52 ExtendedProfile"
  ],
  "dependencies": [
    {
      "consumer": "P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhAlgebra",
      "import": "P196.W20ScalarT240.Terminal56SixSixteenSixteenSourceAlgebra",
      "source": {
        "git_blob": "17f0ac4912e52292bc1cf13370d06239984eb222",
        "bytes": 7164,
        "sha256": "4debbcca35f55dca5f1b24f8ab04a33e42dc96ccdd6b3cd43277f46f8b92afc3"
      },
      "status": "SOURCE_ONLY_UNINVOKED"
    },
    {
      "consumer": "P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhActual",
      "import": "P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhAlgebra",
      "source": {
        "git_blob": "46f7fba9903c3468afb98594bab70521a122a08d",
        "bytes": 9365,
        "sha256": "6ec47e98f9f07de3df3297700781c5142026a53251e6bd724727872c1bfef7b9"
      },
      "status": "SOURCE_ONLY_UNINVOKED"
    },
    {
      "consumer": "P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhActual",
      "import": "P196.W20ScalarT240.Terminal56SixSixteenSixteenSourceActual",
      "source": {
        "git_blob": "b299c43111d510fbff14c749e3d123c5244c7f1b",
        "bytes": 20357,
        "sha256": "04fc86a90082dcc31f436c93af16fb49ac792373aeef3c30888e47bd39869485"
      },
      "status": "SOURCE_ONLY_UNINVOKED_PREENTRY_SELECTION_REPAIR"
    },
    {
      "consumer": "P196.W20ScalarT240.Terminal56SixSixteenSixteenSeventhActual",
      "import": "P196.W20ScalarT240.Terminal53FiveSixSevenIncomingActual",
      "source": {
        "git_blob": "52305953fefc77679af711fba3a439797176d088",
        "bytes": 5500,
        "sha256": "51183c2ee771a918846f4cd0fdb13e56387be65b3abbda37c1f1bbdb5ce32374"
      },
      "status": "SOURCE_ONLY_UNINVOKED"
    }
  ],
  "pending_dependencies": {
    "SourceAlgebra": "17f0ac4912e52292bc1cf13370d06239984eb222",
    "SourceActual": "b299c43111d510fbff14c749e3d123c5244c7f1b",
    "WidthEight": "17bbdfd6ec887f8fb2f98cee016542a344842df2",
    "Cut58Actual": "de3a176ff4880f873dedc2cb0b8521ee980c43c2",
    "Generic52Trap": "99b4b046f8f98e8ff59bdc2b510304c457840916",
    "MiddleAlgebra": "177be612fcb187e9c251f81fd558924ae15118ef",
    "MiddleActual": "52305953fefc77679af711fba3a439797176d088"
  },
  "native_owner": "/root",
  "qualification": "Exact full remote readback completed. No native, diagnostic, accepted replay, or added gate. The packet preserves all SAME-row suffix identities 和 both outer source53 families. Whole original16 exclusion is not claimed."
}
