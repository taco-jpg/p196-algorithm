{
  "status": "COMPLETE_EXCLUDED_SOURCE_NATIVE_PENDING",
  "source": "46a5c0031ed8f6c0552054487d911f1ffabfc1ae",
  "partial": "22bdc0ea7df865e6e75aacbacc967bebbe32c1cf",
  "public_api": "a105eed7f0ef73d94bb8d0c8b1032db7cf800b4c",
  "bounded_lookup": "9d9063206ba1519a96bc2471d3de4c4b99126d93",
  "contract": "The SAME Admissible source at widthL>=4 has terminalcarry0 和 actual outputs[9,9,10,9]. Necessary coefficients/ports only.",
  "actual_equations": {
    "names": "x=a_i,l=c_i,u=c_(i+1),h=c_(L-i),z=c_(L-(i+1)),y=nextColumns_i",
    "low": "u=(x+l)/10",
    "high": "h=(x+z)/10",
    "emission": "y=(x+l)%10+(x+z)%10",
    "bounds": "x<=18; l,u,h,z<=1",
    "reflection": "L-1-i=L-(i+1)"
  },
  "necessary_cases": [
    {
      "source_prefix": [
        4,
        9,
        15,
        4
      ],
      "low_cuts_1_to_4": [
        0,
        0,
        1,
        0
      ],
      "high_cuts_L_minus_1_to_4": [
        1,
        1,
        0,
        0
      ]
    },
    {
      "source_prefix": [
        4,
        9,
        15,
        9
      ],
      "low_cuts_1_to_4": [
        0,
        0,
        1,
        1
      ],
      "high_cuts_L_minus_1_to_4": [
        1,
        1,
        0,
        0
      ]
    },
    {
      "source_prefix": [
        4,
        14,
        14,
        14
      ],
      "low_cuts_1_to_4": [
        0,
        1,
        1,
        1
      ],
      "high_cuts_L_minus_1_to_4": [
        1,
        1,
        1,
        0
      ]
    }
  ],
  "scalar_steps": [
    {
      "output": 9,
      "inlets": [
        0,
        0
      ],
      "necessary_x_u_z": [
        [
          4,
          0,
          1
        ]
      ]
    },
    {
      "output": 9,
      "inlets": [
        0,
        1
      ],
      "necessary_x_u_z": [
        [
          9,
          0,
          1
        ],
        [
          14,
          1,
          1
        ]
      ]
    },
    {
      "output": 10,
      "inlets": [
        0,
        1
      ],
      "necessary_x_u_z": [
        [
          15,
          1,
          0
        ]
      ]
    },
    {
      "output": 10,
      "inlets": [
        1,
        1
      ],
      "necessary_x_u_z": [
        [
          14,
          1,
          1
        ]
      ]
    },
    {
      "output": 9,
      "inlets": [
        1,
        0
      ],
      "necessary_x_u_z": [
        [
          4,
          0,
          0
        ],
        [
          9,
          1,
          0
        ]
      ]
    },
    {
      "output": 9,
      "inlets": [
        1,
        1
      ],
      "necessary_x_u_z": [
        [
          14,
          1,
          0
        ]
      ]
    }
  ],
  "assembly": "Step1 handles sourcecolumn0. Step2 splits column1. Its9 branch uses steps3/5 at columns2/3; its14 branch uses steps4/6. Every port is the actual shared cut, including the two different outgoing carry choices at source coefficient9.",
  "public_predicate": "NineNineTenNineNongrowthEntry retains common terminal0, outer4, lowcut1=0/highcutsL-1=L-2=1/lowcut3=1/highcutL-4=0, then correlated branch-specific source coefficients 和 lowcut2/highcutL-3/lowcut4.",
  "foundation": {
    "source": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "apis": [
      "carry_bounded",
      "folded_carry_transition",
      "folded_emission_no_overflow"
    ]
  },
  "boundary": "All sourcecolumns0..3 are belowL. Everycarrycut<=L. AtL4, L-4 remains actualcarry0; no distinct-port assumption.",
  "prior_work": "No exact public NG99109 classifier found in the bounded queries/retained entry sources. Existing b1e growth prefix theorem requires terminal1. Search is default-branch-only, not a universal novelty claim.",
  "ownership": "Root supplied researcher90/fence1 claim p196-r90-99109-nongrowth-prefix-history, Serotine7222/issue481. No extension of94SmallIncoming or91U1715.",
  "method": "Six narrow ordinary omega lemmas on the existing physical equations; no finite table, inverse DP, scan, or new general inverse engine.",
  "limits": "No predecessor existence, case sufficiency, actual196 membership, further ancestry, finite-age obstruction, or global result.",
  "source_checks": {
    "imports": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "audits": [
      "nine_nine_ten_nine_nongrowth_predecessor_entry"
    ],
    "public_theorems": [
      "nine_nine_ten_nine_nongrowth_predecessor_entry"
    ],
    "partial_body_exact": true,
    "forbidden_tokens": false
  },
  "actions": {
    "native": 0,
    "ref": 0,
    "payload": 0,
    "census": 0,
    "DP": 0,
    "orbit_search": 0
  }
}
