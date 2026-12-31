{
  "schema": "P196_ROOT_NEXT_STEP_DISTINCT_SOURCE_REVIEW_V1",
  "status": "CLOSED_SOURCE_API_ONLY",
  "reviewer": "Root972",
  "author": "native_and_width",
  "private_scalar_author": "width_peer",
  "source": {
    "bytes": 10181,
    "sha256": "93994dc45126335de5d548af441eaca4afe3ccbec0f10544ee94bb3dc4bb2ca6",
    "git_blob": "8a05b38f6b22c05de56ac00ca632511f5f1f0a31"
  },
  "full": {
    "bytes": 2181,
    "sha256": "25d658d543c52946304b6c85e13737490b4e0bf8eab057c0543fb70d83f27415",
    "git_blob": "e7d92738038de2c0e5930377addf4b9a020956c9"
  },
  "imported": {
    "bytes": 180,
    "sha256": "bec85f46d63be4d9315b17145681589fb1446d1a84e6b1d90e61352369f69990",
    "git_blob": "68630212c680c5517001d2a63bc4a4826004124c"
  },
  "plan": {
    "bytes": 26357,
    "sha256": "d035f98b4b832d3dc6dbd62bbc6de49ddbf320e89e9e81879b07a1ee7d76e157",
    "git_blob": "160a5f3daeb4dbcb4a6e8d505ec1177b1d6beda9"
  },
  "checker": {
    "bytes": 4372,
    "sha256": "41e2039462cfd9b2a67226e5a96c10e40417647c62ee113e7263eb254308295b",
    "git_blob": "aeaf84ffcf426ac33fec4ba6e118042e9bdfd8b7"
  },
  "inputs": {
    "bytes": 70122,
    "sha256": "bb0daca94b3574e1ad36140f15fe9819e448df64e19cac20d17f0fededb964ad",
    "git_blob": "b62e8e98fe4cabf98db25b166fbb93923897b0ee"
  },
  "result": {
    "bytes": 2433,
    "sha256": "a7069f01b0062e0b2ea61abd8c9777ed1f9d8aade0b0aafdbef5d85b3b864cb5",
    "git_blob": "d5e39f03b0c0cf1dd1366eb414e01691248b670b"
  },
  "author_packet": {
    "bytes": 2765,
    "sha256": "37d1436cb050f80628e905495d7dfb20f1b222f8268a2af30b842bf81166b110",
    "git_blob": "10289688d80f858e0749c96746cbaee77b258619"
  },
  "passed": 28,
  "failed": 0,
  "manual_assessments": [
    "All original caller premises and argument order remain, except the explicit room strengthening from i+2<L to i+4<L.",
    "The entire earlier-cut conclusion is retained as the first conjunct, on the same rows J,H,G,R,P,current.",
    "Ordinary carries at i+3 follow from the same earlier coefficients J9,H7,G16 and their own row recurrences.",
    "The new reflected recurrences use widthL for J and widthL+1 for H/G. No unrelated reflected bit is substituted.",
    "J's reflected cut0 restricts its next coefficient. Its growing emission and previous9 give Hnext=(Jnext+1)%10+9.",
    "H's reflected cut1 and exact nongrowing emission connect that same Hnext to Gnext.",
    "Rnext9 uses the same growing G emission and G's exact reflected recurrence, yielding Gnext2or11.",
    "The first private Nat lemma then narrows J/H/G to1/11/2 with specified zero bits, or5/15/11 with specified one bits.",
    "Both alternatives imply ordinary Jcut(i+4)=0 and Hcut(i+4)=1.",
    "The next growing G emission makes R(i+4) positive; the inherited SAME R/P cut and original one_zero_cut_advance restrict it to1,2,3,4,9.",
    "In the Jnext1 branch, the next J emission proves H(i+4)>=1 with the same row and reflected carry.",
    "The second private lemma retains the essential exact G reverse equation. It forces R(i+4)>=3, so the first branch leaves only3,4,9.",
    "The complete original four qualified records and three pending records are literal. Earlier-cut is the only added pending provider; all9 nodes and9 project edges are reachable.",
    "This source proves only a finite necessary condition if compiled. It supplies no infinite-nine, strict-return, cap-exclusion or P196 conclusion."
  ],
  "graph": {
    "qualified": 4,
    "pending": 4,
    "nodes": 9,
    "project_edges": 9,
    "events": [
      1,
      0,
      2,
      1
    ]
  },
  "dependency_notice": {
    "source": "e30d2edb784e27ee9a662bd16328ef557ff004ac",
    "actual_outcome": {
      "bytes": 49533,
      "sha256": "c3468a0002d6287400828ebdcaaa7c9a39d3013c8fcade6b290293a44a0f36df",
      "git_blob": "fa308a4b2b09b6a8820035a01ce22068537db2ea"
    },
    "status": "ORIGINAL_PENDING_PAIRED_SUPPLIER_COMPILE_FAILED",
    "required": "New reviewed qualified supplier binding before native entry. Public contract must remain exact."
  },
  "native_calls": 0,
  "provider_replays": 0,
  "source_status": "SOURCE_ONLY_UNCOMPILED"
}
