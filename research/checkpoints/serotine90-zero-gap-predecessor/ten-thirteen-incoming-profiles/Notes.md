{
  "schema": "p196-ten-thirteen-incoming-profiles-notes-v1",
  "status": "SOURCE_ONLY_NATIVE_PENDING",
  "source": "50864499c100ec0ca70d3ef40dcf54af139a8561",
  "mathematical_scope": [
    {
      "part": "Existing argument, public interface",
      "statement": "An admissible growing row with output0=10 has output1≤9, with no caller width premise.",
      "explanation": "82's existing outer-head supplier gives q0=9, low1=0, reflected1=1. SourceL=1 conflicts with the actual terminal growth carry, hence L≥2. The accepted interior equation at1 gives T1+10*low2=q1; low2=q1/10 yields T1=q1%10≤9. The delayed reflected contribution is0. This exposes existing algebra; it is not new third/fourth-profile mathematics."
    },
    {
      "part": "Direct NG corollary",
      "statement": "Output0=10 and output1≥10 force carry qL=0.",
      "explanation": "The actual terminal carry is bounded by1. Its growing branch contradicts the public second-column bound. No width or target-range premise is added."
    },
    {
      "part": "New NG refinement",
      "statement": "For target10/13/(5or14)/(5or14), with targetwidth≥4, all four correlated source profiles and low/reflected cuts are retained.",
      "explanation": "After NG, targetwidth gives sourceL≥4. The first two active cells force q0/q1=5/6, low1/2=0/0, reflected1/2=0/1. Target2=5 forces q2=12, low3=1, reflected3=1; target2=14 forces q2=17, low3=1, reflected3=0. The SAME fourth cell then yields the four recorded cases."
    }
  ],
  "profiles": [
    {
      "target": [
        10,
        13,
        5,
        5
      ],
      "source": [
        5,
        6,
        12,
        12
      ],
      "low": [
        0,
        0,
        0,
        1,
        1
      ],
      "reflected": [
        0,
        0,
        1,
        1,
        0
      ],
      "selected_or_path": [
        "inl"
      ]
    },
    {
      "target": [
        10,
        13,
        5,
        14
      ],
      "source": [
        5,
        6,
        12,
        16
      ],
      "low": [
        0,
        0,
        0,
        1,
        1
      ],
      "reflected": [
        0,
        0,
        1,
        1,
        1
      ],
      "selected_or_path": [
        "inr",
        "inl"
      ]
    },
    {
      "target": [
        10,
        13,
        14,
        5
      ],
      "source": [
        5,
        6,
        17,
        2
      ],
      "low": [
        0,
        0,
        0,
        1,
        0
      ],
      "reflected": [
        0,
        0,
        1,
        0,
        0
      ],
      "selected_or_path": [
        "inr",
        "inr",
        "inl"
      ]
    },
    {
      "target": [
        10,
        13,
        14,
        14
      ],
      "source": [
        5,
        6,
        17,
        6
      ],
      "low": [
        0,
        0,
        0,
        1,
        0
      ],
      "reflected": [
        0,
        0,
        1,
        0,
        1
      ],
      "selected_or_path": [
        "inr",
        "inr",
        "inr"
      ]
    }
  ],
  "profile_convention": "low[i]=carry q i; reflected[i]=carry q(L−i), indexed0..4. Branches include the actual output2/3 equations, not independent product choices.",
  "boundary_handling": "The growing bound explicitly rejects L=1 before using column1. The NG profile never assumes sourceL≥4: it derives this from the original target-width premise and NG. Width4 and other narrow collisions remain covered by the exact equations; no unproved realizability is asserted.",
  "provenance": {
    "manager82_source": "f696889c0ae88ae8a4151f8c43fd56eb51baee97",
    "complete_construction": "4a4ce90a78b19ecded7dd1558ce3312dd36724ef",
    "helper_reuse": "folded_step and overflow_head are complete byte-exact private declarations.",
    "accepted_private_related_source": "f04e9e2f4765d95b7999527cb6730768a964c6d7",
    "accepted_foundation": "8a865176625283648a8a20dd2411ed77670eb0a2"
  },
  "validation": {
    "author_checks": 42,
    "full_types": [
      5,
      5,
      8
    ],
    "total_arguments": 18,
    "full_imported_examples": 3,
    "complete_creation_inverses": 4,
    "displayed_profile_cell_checks": 16,
    "unknown_state_searches": 0,
    "lean_execution": 0,
    "provider_logs_or_artifacts_acquired": 0,
    "ref_changes": 0
  },
  "remaining": "Independent source/API review and native compile/replay/full imported audits remain pending. The complete earlier104189 raw/numeric packets and frozen ten-target host are unchanged."
}
