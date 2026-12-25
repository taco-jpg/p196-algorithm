{
  "schema": "serotine90-regular-six-bounded-certificate-revision-notes-v1",
  "status": "DRAFT_SOURCE_AND_LITERAL_BINDING_SAVED_INDEPENDENT_REVIEW_PENDING",
  "original": {
    "run": 51765588155,
    "job": 160030636715,
    "exit_code": 124,
    "raw_log": "d88b227467c27e45e379d0f28e457cc846a4b6a8",
    "failure_review": "3b7be2f54ae18a166a796ff401e8c8044843e1c8",
    "failure_index": "8ef8bcd59de3d456f5773df969c6348e934d42fb"
  },
  "four_ancestors": {
    "old_source": "2a51e92744c472b5df1fcce32aaf6fa0d7dbe51a",
    "new_source": "cfa0d4308cbc3e16537e1248fc9991d3f07f484b",
    "bytes": 4803,
    "new_certificates": [
      "checked_ancestry_edge_zero",
      "checked_ancestry_edge_one",
      "checked_ancestry_edge_two",
      "checked_ancestry_edge_three"
    ],
    "combination": "For r:Fin4, r.isLt yields exactly val0/1/2/3 via omega. Each branch simplifies only that equality and uses its closed-row certificate. The original combined proposition is unchanged.",
    "markers": [
      "ancestor_zero_finite",
      "ancestor_zero_admissible",
      "checked_ancestry_edge_zero",
      "checked_ancestry_edge_one",
      "checked_ancestry_edge_two",
      "checked_ancestry_edge_three",
      "checked_ancestry_edges"
    ],
    "unchanged": "Literal rows, target, existing admissibility proofs, complete public theorem/documentation/body, imports, global options and final axioms audit remain exact."
  },
  "mod_eleven": {
    "old_source": "cc09a07681cb6be427661c3fdeea7703380fefbf",
    "new_source": "799d1cc7f072efe58cbe9e89a151860c10ed73f2",
    "bytes": 15502,
    "markers": [
      "ten_power_mod_eleven",
      "odd_outer_pair_mod_eleven",
      "core_thirteen_mod_eleven",
      "neutral_core_mod_eleven",
      "complete_regular_core_mod_eleven",
      "even_mask_totals",
      "odd_mask_totals",
      "even_mask_bits",
      "odd_mask_bits"
    ],
    "unchanged": "Deleting only the inserted #check lines and their following blank lines recovers the complete original source byte-for-byte; no theorem statement or proof body changes."
  },
  "controller": {
    "intake": "b237e777e454d6cd368db9c327c8faf773d06061",
    "manifest": "54a888facf8ea2ec3ee0b64228f6e00b4273950d",
    "base": null,
    "intake_changes": 2,
    "manifest_changes": 3,
    "all37_function_bodies_unchanged": true,
    "original_authority_preserved": true,
    "companions_unchanged": {
      "preflight": "815a27353b8b7360af6ee2037ac70a5d7d911fd7",
      "checker": "bd0ba1f9e309272c679c9ed31849f1fd315907bd",
      "collector": "d987928a08a52f6dcc95ad38710f2dd8972c48da",
      "workflow": "d563964a6c9b7d8e1597a9ccdcc85b1d86c0a8b9",
      "registry": "35d64594a047d74ad5c949ffc287d7f7055f7ad1"
    }
  },
  "public_headers": [
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapRegularSixFourAncestors",
      "source_git_blob": "2a51e92744c472b5df1fcce32aaf6fa0d7dbe51a",
      "endpoint": "P196.Actual196NongrowthAdjacency.ZeroGapRegularSixFourAncestors.regular_six_has_four_nongrowth_ancestors",
      "header": "theorem regular_six_has_four_nongrowth_ancestors :\n    Admissible 29 (ancestorRow 0) ∧\n    (∀ r, r < 4 →\n      carry (ancestorRow r) 29 = 0 ∧\n      nextWidth (ancestorRow r) 29 = 29 ∧\n      ∀ i, i < 29 →\n        nextColumns (ancestorRow r) 29 i = ancestorRow (r+1) i) ∧\n    ancestorRow 4 = regularSixTarget"
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapRegularSixModEleven",
      "source_git_blob": "cc09a07681cb6be427661c3fdeea7703380fefbf",
      "endpoint": "P196.Actual196NongrowthAdjacency.ZeroGapRegularSixModEleven.regular_six_mod_eleven_carry_masks",
      "header": "theorem regular_six_mod_eleven_carry_masks\n    (p : Nat → Nat) (L j : Nat) (ha : Admissible L p)\n    (hj : 3 ≤ j) (hL : L = 2*j+13)\n    (h0 : p 0 = 18) (h1 : p 1 = 0)\n    (hpre : ∀ i, 2 ≤ i → i < j → p i = 9)\n    (hmark : p j = 14)\n    (hA : p (j+1) = 3+9*carry p (j+2))\n    (hB : p (j+2) = 4+9*carry p (j+3))\n    (hD : p (j+3) = 1+9*carry p (j+4))\n    (hE : p (j+4) = 8+9*carry p (j+5))\n    (hF : p (j+5) = 5+9*carry p (j+6))\n    (hcentre : p (j+6) = 6)\n    (hmod : DecimalDigits.value p L%11 = 0) :\n    (j%2 = 0 →\n      carry p (j+2) = 1 ∧ carry p (j+3) = 0 ∧\n      carry p (j+4) = 1 ∧ carry p (j+5) = 0 ∧ carry p (j+6) = 1) ∧\n    (j%2 = 1 →\n      carry p (j+2) = 0 ∧ carry p (j+3) = 1 ∧\n      carry p (j+4) = 0 ∧ carry p (j+5) = 1 ∧ carry p (j+6) = 0)"
    }
  ],
  "limits": "Completion markers provide localization only if the compiler output is retained. No source is identified as the original timeout culprit. A future canonical result remains necessary; all original acceptance guards are intact.",
  "independent_review": "Requested from zero_gap_review against both complete source blobs; pending at notes creation.",
  "actions": {
    "native_invocations": 0,
    "controller_executions": 0,
    "old_proof_replays": 0,
    "artifact_payload_acquisitions": 0,
    "ref_or_tree_mutations": 0
  }
}
