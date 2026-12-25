{
  "schema": "ng_history_control_author_notes_v1",
  "status": "COMPLETE_INTAKE_MANIFEST_COMPANIONS_AND_INDEPENDENT_REVIEW_PENDING",
  "contract": {
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-predecessor-history",
    "runtime": "serotine90-nongrowth-predecessor-history",
    "project": "Actual196ZeroGapNongrowthPredecessorHistory",
    "targets": [
      {
        "module": "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
        "source_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineNongrowthPredecessor.lean",
        "source_git_blob": "46a5c0031ed8f6c0552054487d911f1ffabfc1ae",
        "source_checkpoint_path": "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-predecessor-history/ZeroGapNineNineTenNineNongrowthPredecessor.lean.txt",
        "imports": [
          "P196.Foundations.LychrelDigitSums"
        ],
        "endpoints": [
          "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor.nine_nine_ten_nine_nongrowth_predecessor_entry"
        ]
      },
      {
        "module": "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
        "source_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapNineNineTenNineSecondPredecessor.lean",
        "source_git_blob": "f9e170b0bcc16581c003ccb2c2dc11eb4a3c6729",
        "source_checkpoint_path": "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-predecessor-history/ZeroGapNineNineTenNineSecondPredecessor.lean.txt",
        "imports": [
          "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor"
        ],
        "endpoints": [
          "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor.nine_nine_ten_nine_two_predecessor_structure"
        ]
      },
      {
        "module": "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
        "source_path": "lean/P196/Actual196NongrowthAdjacency/ZeroGapThirteenFiveNinePredecessor.lean",
        "source_git_blob": "5d74f76355ca5113a91bd49bfcc6f14de0c0db7d",
        "source_checkpoint_path": "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-predecessor-history/ZeroGapThirteenFiveNinePredecessor.lean.txt",
        "imports": [
          "P196.Foundations.LychrelDigitSums"
        ],
        "endpoints": [
          "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor.thirteen_five_nine_predecessor_entry"
        ]
      }
    ],
    "scope": {
      "modules": 3,
      "replays": 3,
      "audits": 3,
      "accepted": 1,
      "products": 7,
      "files": 8,
      "owners": 1
    },
    "api_prefix": "NG_HISTORY",
    "donor_tag": "control",
    "cli": "CONTROL_DONOR RECEIPT",
    "base": null
  },
  "intake": "ba8c5d624d236d89ac3b590009836f40329a5b83",
  "manifest": "4a75a8252a2cd489b120383df49643b2f656c3af",
  "delta": "68442c22be86c9deed1445fcb3941a1efefadf8d",
  "baseline": {
    "intake": "8de3e98120b8cd3dc7e854ab7bb6a07622ef7855",
    "manifest": "65b2ec62d728bfa114d260c3b5ac1244d4fdd8ac",
    "scope": "accepted Entry3/3/8 controller template; original Control83 remains the sole actual donor"
  },
  "sources": [
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
      "blob": "46a5c0031ed8f6c0552054487d911f1ffabfc1ae",
      "bytes": 5495,
      "imports": [
        "P196.Foundations.LychrelDigitSums"
      ],
      "audits": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor.nine_nine_ten_nine_nongrowth_predecessor_entry"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
      "blob": "f9e170b0bcc16581c003ccb2c2dc11eb4a3c6729",
      "bytes": 14815,
      "imports": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor"
      ],
      "audits": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor.nine_nine_ten_nine_two_predecessor_structure"
      ]
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
      "blob": "5d74f76355ca5113a91bd49bfcc6f14de0c0db7d",
      "bytes": 5528,
      "imports": [
        "P196.Foundations.LychrelDigitSums"
      ],
      "audits": [
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor.thirteen_five_nine_predecessor_entry"
      ]
    }
  ],
  "source_review_authority": {
    "first": "Root supplied frozen46a5 and confirmed its peer review; full peer locator is retained in root's a290 checkpoint.",
    "second_root_review": "b7527c3d3a1d751bc98e90c56a899b2e4e0c5bce",
    "third_peer_review": "21d0893e42314f7540616270bc7936f78c8d831d45"
  },
  "changes": "Only the fresh target aliases, source/import/audit maps, packet/runtime/project labels, audit count and corresponding fresh guards/main labels differ. Complete original Control/Growth/Neighbour/Foundation authority remains exact. The inherited header is retained verbatim; current NG_HISTORY globals and main define this packet.",
  "receipt_schema": "All original Entry intake receipt field names and original authority/history fields remain unchanged; only fresh target/audit/status/path values change.",
  "checks": [
    {
      "check": "All34 inherited helpers byte-exact",
      "pass": true
    },
    {
      "check": "Full executable authority region69716 characters exact",
      "pass": true
    },
    {
      "check": "Inherited pre-selected prefix70113 characters exact",
      "pass": true
    },
    {
      "check": "Exact3 fresh modules/3 first replays/3 audits",
      "pass": true
    },
    {
      "check": "Exact source imports Foundation/first fresh/Foundation",
      "pass": true
    },
    {
      "check": "Only Foundation accepted key and original owner",
      "pass": true
    },
    {
      "check": "Complete original Control donor and genuine3166 ledger unchanged",
      "pass": true
    },
    {
      "check": "Twenty-one fresh products and three target keys absent",
      "pass": true
    },
    {
      "check": "Original7 products plus ledger8 installed without synthesis",
      "pass": true
    },
    {
      "check": "Full25-stage intake inverse and complete manifest inverse saved",
      "pass": true
    },
    {
      "check": "Restorer self-pin matches saved full source",
      "pass": true
    },
    {
      "check": "Candidate base unresolved",
      "pass": true
    }
  ],
  "resource_contract": {
    "wall_seconds": 300,
    "cpu_seconds": 300,
    "memory_kib": 8388608,
    "serial": true,
    "old_native": 0
  },
  "latest_root_clean_checkpoint_hint": "a290285986a24c4af63118232992304107fa2981",
  "base": null,
  "actions": {
    "native": 0,
    "replay": 0,
    "ref": 0,
    "payload": 0
  }
}
