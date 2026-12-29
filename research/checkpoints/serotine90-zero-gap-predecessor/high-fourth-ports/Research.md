{
  "kind": "P196_HIGH_FOURTH_PORTS_RESEARCH_PACKET",
  "created_utc": "2026-12-29 07:49:32 UTC",
  "author": "/root/incoming_review",
  "repository": "taco-jpg/p196-algorithm",
  "status": "SOURCE_ONLY_UNCOMPILED; AUTHOR_REVIEW_PASS; INDEPENDENT_REVIEW_PENDING",
  "native_status": {
    "compile": 0,
    "official_same_object_replay": 0,
    "full_imported_audit": 0,
    "parser": 0,
    "activation": 0
  },
  "objective": "Refine the already selected actual terminal D2=1 branch to exact fourth U/V/R symbols plus SAME-row fifth-column bounds. Retain the full earlier actual ancestor result, including its canonical witnesses, maps, ages, branches, boundary ports.",
  "nonduplication": {
    "reused_scalar": "614fd313d9ee8ef9744692255eb45f780f525844",
    "reused_physical": "795961937c609be2828326e147ddd5a9f3f5fe96",
    "reused_high_ancestor": "b2b06b1f9931c2c0e4e5143afee2624b4b7daa9e",
    "reused_high_ancestor_audit": "3ba573b564338f71165482f5028a5c030358b71f",
    "reused_high_ancestor_peer": "f92e5558c8ffa832dd2b579e05de7c1eeab0be78",
    "prior_tuple_table_replayed": false,
    "prior_ancestry_reproved": false,
    "residual_G3_equals_9_owner": "/root; excluded from this lane",
    "older_incoming14_fourth_owner": "/root/canonical_predecessors; excluded from this lane"
  },
  "mathematical_statement": {
    "notation": "a=U3,b=V3,c=R3,g=G3; x=carry U (L-4),y=carry V (L-4),z=carry R (L-4). U=columnSum p L; V=nextColumns U L; R=nextColumns V L. These x/y/z are not the separate terminal G/E/B inward carries.",
    "scalar_inputs": "The complete supplied FourthNineProfiles a b c g x y z plus the existing match (a=13 ∧ g=13) ∨ (a=14 ∧ (g=14 ∨ g=15 ∨ g=16)).",
    "exact_profiles": [
      {
        "a": 13,
        "b": 7,
        "c": 16,
        "g": 13,
        "x": 1,
        "y": 1,
        "z": 1
      },
      {
        "a": 14,
        "b": 8,
        "c": 17,
        "g": 14,
        "x": 0,
        "y": 0,
        "z": 0
      },
      {
        "a": 14,
        "b": 8,
        "c": 17,
        "g": 15,
        "x": 0,
        "y": 0,
        "z": 1
      },
      {
        "a": 14,
        "b": 8,
        "c": 18,
        "g": 16,
        "x": 0,
        "y": 1,
        "z": 0
      }
    ],
    "fifth_bounds": [
      {
        "g": 13,
        "statement": "9≤U4 ∧ 9≤V4 ∧ 9≤R4"
      },
      {
        "g": 14,
        "statement": "U4≤9 ∧ V4≤9 ∧ R4≤9"
      },
      {
        "g": 15,
        "statement": "U4≤9 ∧ V4≤9 ∧ 9≤R4"
      },
      {
        "g": 16,
        "statement": "U4≤9 ∧ 9≤V4 ∧ R4≤9"
      }
    ],
    "actual_premises": "Exactly the same 22 inputs as actual196000_terminal100_high_fourth_ancestors. D2=1 remains inside the appended conditional conclusion; it is not a new theorem input.",
    "actual_retention": "The complete prior conclusion is the literal first conjunct. Its complete expanded imported-audit conclusion is also the literal first conjunct of the new audit.",
    "new_public_endpoints": [
      {
        "name": "P196.Direct196Nongrowth.Earlier000HighFourthPorts.selected_high_fourth_ports",
        "inputs": 9
      },
      {
        "name": "P196.Direct196Nongrowth.Earlier000Terminal100HighFourthPorts.actual196000_terminal100_high_fourth_ports",
        "inputs": 22
      }
    ]
  },
  "proof_details": [
    {
      "name": "a=g=13",
      "statement": "First emission gives b=6+x, hence b∈{6,7}. The middle division is zero, so c=2b+1+y lies between 13 和 16. Thus c/10=1. The last equation is 33=2c+z; bit bounds force c=16,z=1, then b=7,y=1,x=1.",
      "lean": "private thirteen_exact"
    },
    {
      "name": "a=14 with g≥14",
      "statement": "First emission gives b=8+x. If b=9, the reverse V quotient forces y=0; the middle equation gives c=9; the reverse R quotient forces z=1; the final equation gives g=9, contradiction. Thus b=8,x=0,c=17+y. Consequently g=14+2y+z.",
      "lean": "private fourteen_formula"
    },
    {
      "name": "three selected large g values",
      "statement": "With y,z≤1, the exact formula yields (y,z)=(0,0),(0,1),(1,0) for g=14,15,16 respectively. This is symbolic arithmetic on the original bits; no new bits are chosen.",
      "lean": "private fourteen_exact_cases"
    },
    {
      "name": "actual profile and width",
      "statement": "Project hOld.1 to the whole upstream result; its first nested result gives hPrior : PriorFourthContract. hPrior.2 supplies the exact FourthNineResult on U,V,R. hPrior.1.1.2.1 supplies 5≤L. The existing terminal link supplies the matched U3/G3 under D2=1.",
      "lean": "actual196000_terminal100_high_fourth_ports; private fourth_profiles"
    },
    {
      "name": "admissibility on the same common width",
      "statement": "Canonical p gives Admissible L U. The supplied carryU L=0 and carryV L=0 normalize nextWidth to L, giving Admissible L V and Admissible L R without row replacement.",
      "lean": "canonical_admissible; admissible_next; nextWidth; typed hUFlat and hVFlat"
    },
    {
      "name": "fifth-column transfer",
      "statement": "At active index4, reflected transition gives carry row (L-4)=(row4+carry row(L-5))/10 for each of U,V,R. Symmetry and admissibility are supplied by the same row. Carry at L-5 is bounded by1. Inward fourth bit0 forces row4≤9; bit1 forces row4≥9. Equality9 is intentionally retained.",
      "lean": "private fifth_bounds_from_ports; fifth_sub; back_zero_le; back_one_ge"
    }
  ],
  "source_api_review": {
    "symbolic_public_solver_calls": 0,
    "all_public_reasoning": "Named scalar and private physical lemmas; the two public proofs only project, specialize, transport, then assemble contracts.",
    "library": "Only existing project imports; no Mathlib or external tactic import added.",
    "lean_syntax": "Manual source/API review only. rcases unfolds reducible proposition definitions; exact/have use definitionally equal local row aliases; no parser execution.",
    "audit_coverage": "One full expanded example per new endpoint. Scalar audit expands the complete FourthNineProfiles premise and conclusion plus HighFourthPorts. Actual audit preserves the complete prior expansion and expands both new proposition definitions.",
    "first": {
      "bytes": 17528,
      "computed_git_blob": "06240b78394e10c3a451fc93c679a90a59907559",
      "sha256": "5f8e19452b3978c1923d67b4ab94a9aa3f2eb5a480c8f9da519cde9428b9071b",
      "git_blob": "06240b78394e10c3a451fc93c679a90a59907559",
      "readback": "EXACT"
    },
    "checks": "16/16 first textual/API comparisons passed."
  },
  "failure_history": {
    "source_revisions": [],
    "audit_revisions": [],
    "observed_lean_failures": [],
    "execution": "No Lean/compiler/checker/parser execution. This packet makes no native acceptance claim.",
    "constraints": "No palindrome parity assumption, no G3=9 converse, no assertion that S3=12 or U3=14 is impossible. Existing rejected parity approach remains recorded at4bdd860f0572879dc7c4cff6c69122e0fdd28783."
  },
  "dependencies": [
    {
      "module": "P196.Direct196Nongrowth.Earlier000NineFourthScalar",
      "source": "614fd313d9ee8ef9744692255eb45f780f525844",
      "audit": "98965858a122ac78b68a0e7acb341711fab37105",
      "status": "ROOT_REPORTED_NATIVE_ACCEPTED; no replay here"
    },
    {
      "module": "P196.Direct196Nongrowth.Earlier000NineFourthPhysical",
      "source": "795961937c609be2828326e147ddd5a9f3f5fe96",
      "audit": "eb7f1546e8c8f96783877e8ef3aa144b00bf71a2",
      "status": "ROOT_REPORTED_NATIVE_ACCEPTED; no replay here"
    },
    {
      "module": "P196.Direct196Nongrowth.Earlier000Terminal100HighFourthAncestors",
      "source": "b2b06b1f9931c2c0e4e5143afee2624b4b7daa9e",
      "audit": "3ba573b564338f71165482f5028a5c030358b71f",
      "peer": "f92e5558c8ffa832dd2b579e05de7c1eeab0be78",
      "status": "SOURCE_PEER_PASS; native pending at this packet freeze"
    },
    {
      "module": "Foundation",
      "source": "8a865176625283648a8a20dd2411ed77670eb0a2",
      "apis": [
        "folded_carry_transition",
        "carry_bounded",
        "admissible_next",
        "canonical_admissible"
      ],
      "status": "ACCEPTED_PROVIDER; no compile/replay here"
    }
  ],
  "resume": {
    "work_files": "All four exact source/audit blobs plus the first comparison are immutable and read back in full. Root can anchor them without reconstructing any argument.",
    "required_gates": "Independent full source/API review; then Root-controlled native compile, official same-object replay, full imported audit when the exact dependency closure is accepted.",
    "branch_mutations": 0,
    "ci_dispatches": 0
  }
}
