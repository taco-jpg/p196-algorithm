{
  "schema": "p196-hosted646-verified-recovery-author-report-v1",
  "status": "DISABLED_COPY_ONLY_CANDIDATE_AUTHOR_CHECKS_PASS",
  "selected": {
    "controller": {
      "bytes": 30661,
      "sha256": "c175b73e913066863bb1b09b24a4e4cab9ab5e9c12a8b2fa29f173debd711882",
      "git_blob": "a5eb8c8c0239e0ed217c37ab02ea032881be05da"
    },
    "plan": {
      "bytes": 8527,
      "sha256": "c4ba00fa16ba7e53460f0834e1c11e5d81c7207c3f132d81bbf3cd75cdbc0457",
      "git_blob": "c6d781a9ac1ec9275692c206de2a69d45546f0b6"
    },
    "workflow": {
      "bytes": 3762,
      "sha256": "8b4aad3e0bf3dc8a1b375be92f2acce44b81fcee8ca0a5f81453d82ec52e298b",
      "git_blob": "61e6bfcf09e3060144fef66b0025c9c0f1a053b4"
    },
    "disabled_activation": {
      "bytes": 1311,
      "sha256": "6f7166c5b3bfed444f84981a42444277e211408eb7f7787f0e8528f086167e9d",
      "git_blob": "809f923441f02a6c953b29777f9fffa1716bdba2"
    }
  },
  "author": "/root/issue_frontier",
  "independent_control_review": "PENDING_ROOT",
  "checks": 159,
  "failed": 0,
  "evidence": {
    "Inputs": {
      "bytes": 360319,
      "sha256": "8cfcca513a247fc1fb8faf83ad585da91ba159e3b7e1f1fcb2bbca01a8e9a2d7",
      "git_blob": "e695bf32d8447dfc282e7fe4f0d19ca796de41ac"
    },
    "Checker": {
      "bytes": 11092,
      "sha256": "8b93ca5b8059679f78abf2940015d49f2897378d0d13573c2a18345122e69410",
      "git_blob": "edb2ed3b77a35a21c95da12aa6b3b2fdbf9fa0fb"
    },
    "Result": {
      "bytes": 12234,
      "sha256": "94116642e35747a15fd1401bcc91cdd7510c776b89938a0b4ba0d9099a59cede",
      "git_blob": "c85fc4d9e8bf4a0087cfb5b7e6baf3568e0c1816"
    },
    "Delta": {
      "bytes": 46809,
      "sha256": "f88ece76219f397c8c4e95f4d6d2c6415857134a83429d80dd4479ea3dbd8643",
      "git_blob": "779e53a84f7f935aad95fd95267d663fa9eb1827"
    },
    "Protocol": {
      "bytes": 4920,
      "sha256": "fb79105b17e6ae69d04bc161e26b36f51a0d08e7965a4d143ff159e17d6f6e66",
      "git_blob": "54d07c3c75f648589edd812fb9ff75ad2ea6a493"
    },
    "StageContract": {
      "bytes": 5020,
      "sha256": "609ac0be5430a4aa6b2fd017a0c68e78addc4dc63738514f6a87b92b57252883",
      "git_blob": "3824d167f306158c4891dde475ac76a13a6d04ca"
    },
    "InitialChecker": {
      "bytes": 11051,
      "sha256": "b96a2bd4abf2736aa0cf4373193d4a2380cfb8312e877a43ff9627922d450cc6",
      "git_blob": "9d5632312812cbf5c7ea82f173851a1948205347"
    },
    "InitialResult": {
      "bytes": 12236,
      "sha256": "33e4073a8d39387d933b82f461f616028d5fda3c58060eccf2d90842da59e466",
      "git_blob": "c00b4d2cee9fce8b43a5d382c753ae1fd5b685db"
    },
    "ObserverCorrection": {
      "bytes": 1910,
      "sha256": "8a29b1746e2296f62b39f5f8db396754405fcafe6f59bdd3ce1707b4a6ec14eb",
      "git_blob": "7d9bf5014bc1d22eb5f615b64bf4616a0c79a883"
    }
  },
  "assessments": [
    {
      "id": "A01",
      "topic": "Original scope",
      "assessment": "The fixed successful646 run/artifact/report identities were supplied by Root. No original endpoint was fetched by this author; source646 is never invoked by the recovery."
    },
    {
      "id": "A02",
      "topic": "Literal transport reuse",
      "assessment": "Twelve original603658 helpers are byte-literal by exact function extraction. The original one-request download budget, archive digest/length check, token-free signed request and no-retry behavior remain intact."
    },
    {
      "id": "A03",
      "topic": "ZIP guard scope",
      "assessment": "Path canonicality, traversal/duplicate/symlink/special-file/parent collisions, encryption and size bounds remain unchanged. Only the stale99-file equality is made conditional; new archive count stays unknown until measured."
    },
    {
      "id": "A04",
      "topic": "Activation",
      "assessment": "Read-only main push,first run/attempt,exact script bootstrap,actual parent/event join,only-added ACTIVATE diff and independent exact-control PASS are mandatory."
    },
    {
      "id": "A05",
      "topic": "Acyclic pins",
      "assessment": "Plan does not embed its own controller/workflow pin. Controller binds plan,workflow binds controller,ACTIVATE binds all plus actual parent and distinct peer. Disabled template cannot pass."
    },
    {
      "id": "A06",
      "topic": "Selected paths",
      "assessment": "Fourteen unique component suffixes are required, with ambiguity rejected. They cover full report,receipts,four merged original stage logs,both object copies and the original359 regression."
    },
    {
      "id": "A07",
      "topic": "Full report link",
      "assessment": "The818533-byte report must match the externally supplied full SHA256 and Git identity. Completion,observation and consumption links are checked against original selected bytes."
    },
    {
      "id": "A08",
      "topic": "Original stage logs",
      "assessment": "Exact four labels,kind/role and relative log paths come from the held immutable Run.stage/LocalRun code. Original log fingerprints are checked; no stage is rerun."
    },
    {
      "id": "A09",
      "topic": "Object copies",
      "assessment": "Preserved evidence object and original work object are read separately and compared byte for byte. Both original members and reported permissions remain in the manifest/archive; no executable mode is applied."
    },
    {
      "id": "A10",
      "topic": "Original regression",
      "assessment": "The359-check PASS record and wrapper link are inspected as original data. The regression script,14 tests,receivers and native target are not executed."
    },
    {
      "id": "A11",
      "topic": "Compression",
      "assessment": "Standard zlib level9 encodes the exact original bytes. Each compressed stream and original file has complete length/SHA256/Git pins. Identical originals have explicit byte-checked aliases."
    },
    {
      "id": "A12",
      "topic": "Terminal limits",
      "assessment": "Whole payload set,including compressed manifest/summary,is budgeted before emission:262144 compressed bytes total,16MiB raw per file,6144 compressed bytes per chunk,524288 controlled log bytes."
    },
    {
      "id": "A13",
      "topic": "Failure custody",
      "assessment": "Archive is saved before ZIP inspection. Selected originals,compressed streams and metadata survive bound/link failures; STOPPED is bounded and does not infer a new native outcome."
    },
    {
      "id": "A14",
      "topic": "Receiver compatibility",
      "assessment": "Chunks fit Root faaf decoder's65536-character part bound,128-part bound,262144 compressed bound and16MiB exact output bound. Official Pako execution remains Root-owned; no duplicate decoder test claim."
    },
    {
      "id": "A15",
      "topic": "Actual author evidence",
      "assessment": "159 source/identity/inverse/binding and isolated contract checks passed in V8. Initial159/2 observer false positives and exact two-line repair are preserved. No candidate change resulted. Python and artifact handling remain unexecuted here."
    }
  ],
  "historical_transport_peer": "c30cdeec385c403ad82e9c2847ef3d8ad28c8d21",
  "operations": {
    "python_execution": 0,
    "archive_acquisition": 0,
    "job_log_acquisition": 0,
    "native_execution": 0,
    "provider_execution": 0,
    "test_replay": 0,
    "target_replay": 0,
    "ref_mutations": 0,
    "workflow_activation": 0
  },
  "actual_execution_limits": "Author checks are pure V8 comparisons and ten isolated suffix/identity contract fixtures. They do not establish Python execution, ZIP acquisition, compression output size, or native acceptance.",
  "remaining_unknowns": [
    "Actual archive member count",
    "Measured selected compressed size and controlled log size",
    "Original full report/log/object bytes until Root's reviewed recovery runs"
  ],
  "qualification": "The original native result belongs to Root's original successful run. This candidate only recovers immutable original evidence and preserves the entire archive. Root owns distinct review, final parent binding and sole activation."
}
