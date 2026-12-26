{
  "schema": "p196-canonical104189-sixth-independent-peer-v1",
  "status": "PASS_SOURCE_ONLY_NO_CORRECTION",
  "source": "3238daa08737b1c5864da2f43373bc4558fb05f8",
  "author_index": "8f34c037c4c7e291375b19676969d66aef437796",
  "complete_inputs": "861fb01cc8ef77e58621188d2aba0b654a4968ce",
  "independent_checks": 29,
  "author28_reproduced_exact": true,
  "scope": {
    "full_arguments": [
      10,
      10
    ],
    "source_bytes": 4542,
    "witnesses": 8,
    "retained_facts": 16,
    "raw_application_arguments": 23,
    "creation_inverses": 4,
    "definition_inverse_stages": 2
  },
  "mathematical_review": [
    {
      "subject": "Preserved canonical representatives",
      "finding": "CanonicalFourIncomingSixth is the parent CanonicalFourIncomingFifth existential with only the support names changed. The four digit functions a,b,c,v and widths A,B,C,V remain those supplied by the parent theorem. All24 witness/fact tuple entries are returned in the same order."
    },
    {
      "subject": "Preserved old conclusion",
      "finding": "The parent hOld:FifthColumnData is retained literally in the first conjunct of SixthColumnData. The proof does not substitute the freshly recomputed first conjunct from the raw sixth theorem. Therefore the whole original fifth result, including its correlated oldest fifth alternatives, remains attached to the same rows."
    },
    {
      "subject": "Complete raw physical application",
      "finding": "The raw sixth theorem receives columnSum v V, columnSum c C, columnSum b B, columnSum a A, then V,C,B,A, their admissibility facts in that order, hVC/hCB/hBA, and hvc/hcb/hba. Its target-width premise is transported through hAL. Its four output equations follow by symmetry/transitivity from the supplied target d/L join hda. Only the raw theorem's second conjunct is appended."
    },
    {
      "subject": "Width and active columns",
      "finding": "The existing hL:4<=L supplies the four bounds needed by hda0..3. The width rewrite leaves4<=L and the following exact hL remains necessary; there is no redundant trailing decide or inference about out-of-range target columns. All additional sixth-column width/carry requirements are provided by the already reviewed raw theorem on the same witnesses."
    },
    {
      "subject": "Actual orbit time",
      "finding": "The actual wrapper calls the existing parent at the original k with hk:4<=k and the supplied Canonical(orbit196k)dL. It then attaches the split at n=orbit196(k-4). It neither selects new canonical digits nor adds an ancestor/existence/age assumption."
    },
    {
      "subject": "Interface and inverse",
      "finding": "Both full10 public headers match their parent headers except theorem/result names. Both imported examples retain the complete telescope and use all10 arguments in order. All four creation inverses and both support-definition forward/reverse stages recover exact bytes."
    }
  ],
  "dependency_sources": [
    {
      "source": "0703376415dc82db585cc9b5b186ca1dfcf58f00",
      "peer": "0aad776da56035b452041e8184c9292fc684baa1",
      "native": "PENDING"
    },
    {
      "source": "32885609cf557582f50fb1f4a6770f9d04a38284",
      "peer": "e70aa97fc8daf82eef6af933d1b9ce7761ea66bc",
      "native": "PENDING"
    },
    {
      "source": "4975cb965943f3c305bd7b04fd1bb3029e382500",
      "peer": "a65c719132c5a39d253906201e32318198882f24",
      "role": "Transitive support definition only",
      "native": "PENDING"
    }
  ],
  "qualifications": [
    "All source/API/audit bodies were inspected as immutable text. No Lean compilation, kernel replay or actual axiom verification occurred.",
    "The source remains outside the frozen eighteen-target gate.",
    "No occurrence, canonical existence beyond the conditional parent result, global196 exclusion, new census, controller action, provider acquisition or ref change is claimed."
  ],
  "typed_map": {
    "witnesses": [
      "a",
      "A",
      "b",
      "B",
      "c",
      "C",
      "v",
      "V"
    ],
    "retained_fact_names": [
      "ha",
      "hb",
      "hc",
      "hv",
      "haAdm",
      "hbAdm",
      "hcAdm",
      "hvAdm",
      "hAL",
      "hda",
      "hBA",
      "hba",
      "hCB",
      "hcb",
      "hVC",
      "hvc"
    ],
    "kept_fifth": "hOld",
    "appended": "hSplit",
    "raw_arguments": 23,
    "public_arguments": [
      10,
      10
    ]
  }
}
