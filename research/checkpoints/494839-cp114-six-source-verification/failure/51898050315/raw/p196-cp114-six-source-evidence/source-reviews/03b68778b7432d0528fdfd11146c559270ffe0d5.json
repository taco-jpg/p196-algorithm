{
  "schema": "p196-independent-labeled37-to45-source-review-v1",
  "reviewer": "semantic_review",
  "outcome": "PASS_SOURCE_MATH_API_LITERAL_BINDINGS_WITH_COMPILE_UNKNOWN",
  "source": {
    "git_blob": "27e82c1c3ff95b973de6139cdcf4bda9cccb0440",
    "bytes": 18789,
    "sha256": "78bca9af9d21371cc1981fd0e1a5d40ff639eedabac64f9b1fae3ae0dabc53b3"
  },
  "original_saved_data": {
    "git_blob": "b79c8b3c01258a6d90ae2693f15b56a0d3d5769f",
    "bytes": 35072,
    "sha256": "94251301879c455a23724f61a06e1100ff2ce60586865ac04a8fd99194c820c4"
  },
  "comparison": {
    "git_blob": "bb35299a4d15e97ff653ba0294bc54f14d6ea9e0",
    "bytes": 258217,
    "sha256": "118dda029e8cb6b9fc76fc950598fe27fc883b452ac583215db2cbd28dce891a",
    "created": true,
    "full_text_readback_exact": true
  },
  "complete_source_review": {
    "declarations": 32,
    "definitions": 19,
    "finite_statements": 11,
    "actual_endpoints": 2,
    "complete_types_and_bodies": true,
    "actual_transition_calls": 8,
    "checks": 154,
    "failures": 0
  },
  "original_data_binding": {
    "labels": [
      6,
      7,
      8,
      9,
      11
    ],
    "phase_records": 45,
    "literal_states": 364,
    "same_order_records": 27,
    "key_order_permutations": 18,
    "added_states": 0,
    "missing_states": 0,
    "duplicate_states": 0,
    "transition_or_census_execution": false
  },
  "public_actual_types": [
    {
      "name": "caps_phase37_labeled_terminal_profile",
      "type": "theorem caps_phase37_labeled_terminal_profile\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw6 : 6≤width)\n    (d : Fin 5)\n    (h37 : (rows.getD (b+37) []).take 6=[12,11,4,7,12,label d]) :\n    (label d=6 ∧ (rows.getD (b+45) []).take 4∈[[4,5,10,9],[4,5,12,14]]) ∨\n    (label d=11 ∧ (rows.getD (b+45) []).take 4=[4,5,10,9])",
      "type_identity": {
        "git_blob": "94b87b3d17dbe0101fa5aba0ca296a370bfae3e9",
        "bytes": 402,
        "sha256": "518af2e861fdce61ed5a6bd8fabc35520190280f65ac80b3c8614e9a075ad444"
      }
    },
    {
      "name": "caps_phase20_low_twelve_phase45_correlated_profile",
      "type": "theorem caps_phase20_low_twelve_phase45_correlated_profile\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw11 : 11≤width)\n    (h20 : (rows.getD (b+20) []).take 4=[12,15,9,3])\n    (hA : (rows.getD (b+20) []).getD 4 0=3)\n    (hB : (rows.getD (b+20) []).getD 5 0=5 ∨\n      (rows.getD (b+20) []).getD 5 0=14)\n    (hC : (rows.getD (b+20) []).getD 6 0=2 ∨\n      (rows.getD (b+20) []).getD 6 0=11)\n    (hD : (rows.getD (b+20) []).getD 7 0=7 ∨\n      (rows.getD (b+20) []).getD 7 0=16)\n    (h18 : (rows.getD (b+18) []).take 4=[1,15,12,8])\n    (hN : (rows.getD (b+20) []).getD 8 0=15)\n    (h21 : (rows.getD (b+21) []).getD 8 0=12)\n    (h27 : (rows.getD (b+27) []).getD 6 0≠10)\n    (h36 : (rows.getD (b+36) []).getD 4 0=15) :\n    ((rows.getD (b+36) []).getD 6 0=0 ∧\n      (rows.getD (b+45) []).take 4∈[[4,5,10,9],[4,5,12,14]]) ∨\n    ((rows.getD (b+36) []).getD 6 0=5 ∧\n      (rows.getD (b+45) []).take 4=[4,5,10,9])",
      "type_identity": {
        "git_blob": "d374c8bf025716fb914d62a2b817f61fa578cb31",
        "bytes": 993,
        "sha256": "c09cec280bd3779ea08b367b1479849680040aa0ffe42d5e321340daeb07dd97"
      }
    }
  ],
  "essential_findings": [
    "All five labels remain separate from phase37 through phase45; the complete saved lists match every literal tree.",
    "The source uses the actual omitted carry from the same rows and base. Finite certificates cover both Fin2 carries without selecting an independently convenient value.",
    "Retained depths are 6,6,6,6,5,5,5,5,4; the only cropped source phases are40 and44.",
    "The phase45 filter is supplied by accepted Terminal53Caps on the same original rows, not by an added terminal premise.",
    "The original LOW/N12 wrapper retains its exact width>=11 and h20,hA,hB,hC,hD,h18,hN,h21,h27,h36 block; no new carry or source-domain premise appears.",
    "Q36 seventh T maps to Q37 sixth D=T+6. Terminal compatibility leaves T0 with [4,5,10,9] or [4,5,12,14], and T5 with [4,5,10,9].",
    "No circular dependency or concrete source/API defect was found."
  ],
  "verification_boundary": {
    "original_first_compile": "UNKNOWN due reported host transport loss",
    "observed_successful_module_compile": false,
    "accepted_original_object": null,
    "observed_axiom_lists": null,
    "finite_kernel_certificates": "Eleven proposed decide +kernel proof bodies inspected; not executed in this review",
    "reviewer_Lean_invocations": 0,
    "native_acceptance_claim": false,
    "new_transition_execution": false,
    "new_census": false,
    "source_changed": false,
    "original_artifact_acquisition": false,
    "refs_changed": false,
    "pending": "Observed exact-source module verification and its raw outcome; this source peer does not replace that result."
  },
  "dependencies": {
    "tree_api": "2f83223eb780074ee8cacee6047fb16f8db62dd2",
    "guarded_actual_transport": "7d2e535afe77d2cd69b030b6b8372c4aacd11356",
    "original_forced_S15": "f71fbf07cfd14e1897a6129dbb01f5349867c256",
    "original_caps_terminal_supplier": "0335387a6cb04b90a835f9f0ae44fd45e23b9c19",
    "exact_terminal_profile_type": "fe2e26ba6900bfe91e860f5916bc8f889da903c3",
    "exact_terminal_domains": "cced9c2780e2b44f87c0d7d677ed5cacf8726c32"
  },
  "blockers": []
}
