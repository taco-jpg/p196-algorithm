{
  "schema": "p196.source-handoff.v1",
  "root": "semantic_pending/phase56_six_sixteen_sixteen_width_eight/false_elim_repair",
  "status": "SOURCE_ONLY_UNINVOKED",
  "subjects": [
    {
      "module": "P196.W20ScalarT240.Terminal56SixSixteenSixteenWidthEight",
      "path": "semantic_pending/phase56_six_sixteen_sixteen_width_eight/false_elim_repair/source/P196/W20ScalarT240/Terminal56SixSixteenSixteenWidthEight.lean",
      "git_blob": "eac680f4942a1a3d7ab9e8210843ffd1f0abb7c2",
      "bytes": 11339,
      "sha256": "b4c5d2e3fe481fbd31f4a23ea1fa16d4758b3ebd8508a86f51c03e734fa5108f",
      "status": "SOURCE_ONLY_UNINVOKED",
      "remote_full_readback": true,
      "audits": [
        "W20ScalarT240.Terminal56SixSixteenSixteenWidthEight.last_base",
        "W20ScalarT240.Terminal56SixSixteenSixteenWidthEight.physical160",
        "W20ScalarT240.Terminal56SixSixteenSixteenWidthEight.seventh57_image",
        "W20ScalarT240.Terminal56SixSixteenSixteenWidthEight.caps_phase56_six_sixteen_sixteen_width_profile",
        "W20ScalarT240.Terminal56SixSixteenSixteenWidthEight.caps_phase56_six_sixteen_sixteen_width_eight"
      ]
    }
  ],
  "index": {
    "git_blob": "09dbf0e683195ecd6a112cb83e84b8c7278dd4c5",
    "bytes": 3211,
    "sha256": "ae8704e75592504a3ca3040d03c2a5b6c33ddcbed2c65ab0d1d25ff0abe5cab0"
  },
  "api": {
    "git_blob": "ab5e29d12f74cce4fcb55fb4ca6934124f675849",
    "bytes": 561973,
    "sha256": "536b7925357f7a6b6ecc6428f087a3d330ef04f3eb44ae4350cf749539279be1"
  },
  "comparison": {
    "git_blob": "2ec24fe78163c5a5ab34c4801eb1149c8db11349",
    "bytes": 19613,
    "sha256": "861dea2f6f4daf05c45beb89c6cb7213000cd0875d73742ec2c3285537036de2"
  },
  "inverse": {
    "git_blob": "b7f1d3bdb63b4700890fb45017c221ece31828cc",
    "bytes": 1896,
    "sha256": "55ae73427a9ef1d4f188c394038430182dbbb378d1516cff486db2b9ed90e29a"
  },
  "scope": {
    "git_blob": "a35a5a767e36d45092cfe61b5c06b43ff9146976",
    "bytes": 2909,
    "sha256": "b066e9e9d669789700a539a591a376cf672e971863e1c3dfd751264a4e1a3bcc"
  },
  "counts": {
    "indexed_files": 8,
    "checks": 72,
    "failed": 0,
    "own": 16,
    "unchanged_types": 16,
    "unchanged_other_bodies": 15,
    "called": 64,
    "whole_sources": 24,
    "audits": 5
  },
  "measured_repair": "Only False.elim is added around the existing contradiction in the width=7 branch. All 16 declaration types, 15 other bodies, imports, options and five ordered audits are exact.",
  "predecessor": {
    "source": {
      "git_blob": "17bbdfd6ec887f8fb2f98cee016542a344842df2",
      "bytes": 11326,
      "sha256": "562325b405bde71d54966c3a6724f609cf7d3f51f13e798b70572fd801ed72ab"
    },
    "status": "REJECTED_NATIVE30",
    "stdout": {
      "git_blob": "3344a51157461477e8e3519fc33b756124d0e3b5",
      "bytes": 904,
      "sha256": "826acabcd2e8890e3dbc96459c034ed3a3ad38208b7082db5b7da42409769755"
    }
  },
  "dependent": {
    "source": "b299c43111d510fbff14c749e3d123c5244c7f1b",
    "status": "UNINVOKED_NATIVE30_ROOT_REPORTED"
  },
  "original_caller": {
    "width": "Nat; no lower-bound premise",
    "rows": "List (List Nat)",
    "caps": "capsB width rows=true",
    "base": "base=0 or80 or160",
    "source56": "actual56.take3=[14,12,6]; actual56 fifth=16; actual56 sixth=16"
  },
  "result": "Original caller derives width>=8; the width7 physical boundary closes through same actual55,56,57,58 rows.",
  "native_owner": "Root",
  "qualification": "No native, query, accepted classifier replay, object export or host probe. The new source is uninvoked. Exact original receipt is held by Root's recovered native30 export; no receipt is reconstructed here."
}
