{
  "status": "COMPLETE_INACTIVE_EIGHT_AUDIT_COMPANIONS_REVIEW_PENDING",
  "intake": "b3d0e9ce409b3fb85605f3557ed8fdc0b8742db1",
  "manifest": "de84c7a595dfb025ca569dc75655fb8891027fc7",
  "files": {
    "preflight": "3b9d85f878ae172d295dcd678866625e5f01adb6",
    "checker": "dff3d21e511db200684ca29347d580b31e73d92d",
    "collector": "7b12823c2934882d5da7206dca9468605bd50ba7",
    "workflow": "a382595f78b2b900ba32193f69476ddf7170dd98",
    "registry": "c824bdc87528b85216fa2a11e5f6d2e975b07974"
  },
  "api_count": 55,
  "scope": {
    "fresh_modules": 3,
    "first_official_replays": 3,
    "ordered_audits": 8,
    "accepted_imports": 1,
    "original_products": 7,
    "installed_original_files": 8,
    "owners": 1
  },
  "guarded_fields": [
    "manifest.base_commit",
    "ENTRY_PARITY_BLOBS[PARITY_MODULE]",
    "ENTRY_PARITY_BLOBS[DESCENT_MODULE]",
    "ENTRY_PARITY_ENDPOINTS[DESCENT_MODULE]",
    "ENTRY_PARITY_AUDITS"
  ],
  "reviewed_sources": {
    "entry": "26ea0f690a6d8875499922414fc7e2f3cbdfa939",
    "parity": "9afc88b0d3d0cfcb1ecdd254e5018a51147716e0",
    "descent": "4713bdc0e9426c9aa9152440eb83decdb8c36d95"
  },
  "checks": [
    [
      "direct_base",
      "Preflight demands three fresh source files and one registry, all absent from direct parent, unchanged canonical controls, exact one ownership file."
    ],
    [
      "early_guards",
      "Workflow calls both original-Control and fresh-target guards before installer or artifact download; null target/base fields cannot launch."
    ],
    [
      "fresh_scope",
      "Three requested build roots, three first replays, zero unchanged/incomplete replays, exactly eight ordered observed audits with standard permitted axioms."
    ],
    [
      "one_original",
      "Only Foundation source and seven products are matched at checkout; all byte hashes and inode/mtime/ctime fingerprints remain unchanged."
    ],
    [
      "control_provenance",
      "The original accepted Control source and seven exact product pins are validated in the donor only. No current checkout Control source/output is required."
    ],
    [
      "partial_ledger",
      "Original3166-byte ledger is authenticated. Foundation's missing entry stays missing; live ledger equals that unchanged map plus exactly the three fresh keys."
    ],
    [
      "source_and_object",
      "Each fresh source Git identity and report SHA are matched; the actual olean/trace pair binds its first official key and live ledger entry. All21 outputs are recorded."
    ],
    [
      "old_authorities",
      "Original Control1/1/1 binding and all consumed588 payloads plus binding retained; original Growth2/3, Neighbour3/5 and92af Foundation metadata/report histories unchanged."
    ],
    [
      "failure_preservation",
      "Collector has no success/source-pin guard; missing early fields default to empty consumed map and partial failures remain bound. Complete original/control subtree is retained."
    ],
    [
      "resource_bounds",
      "Canonical verifier and intake retain300-second wall/CPU and8GiB virtual-memory bounds; replay/thread/batch settings stay serial. No proof or cache command was added to intake."
    ],
    [
      "inverses",
      "All five source transformations have exact complete forward/inverse comparisons;71 journal entries retained. All55 intake references resolve."
    ],
    [
      "mathematical_scope",
      "Registry/result prose records necessary supplied-source structure only. No final hlow, first-hit descent, predecessor existence or actual196 claim."
    ],
    [
      "V2_exact_delta",
      "Only the fresh audit7→8 count/prose and appended fifth Descent endpoint/scope sentence changed after V1. Original seven Foundation products, genuine partial ledger, all authority and resource guards are unchanged."
    ]
  ],
  "actions": {
    "python": 0,
    "lean": 0,
    "kernel_replay": 0,
    "payload_download": 0,
    "cache": 0,
    "ref": 0,
    "activation": 0
  },
  "delta_chain": [
    "cb1c0fa9c1a9f646de5ab608d689233798bc649c",
    "dd2ce9af870e945ac985129e6beb167f1d6c3be8"
  ],
  "source_review": "5e25d2f674eb2b110c109f643b398d78e8ebefaa",
  "root_source_review": "95a5ee57b34cfe61a0cc02774de413a770ed0b9a"
}
