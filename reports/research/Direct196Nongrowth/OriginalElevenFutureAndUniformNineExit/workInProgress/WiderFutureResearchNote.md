{
  "schema": "p196-author387-e-high-correlated-ports-research-note-v1",
  "status": "PRIORITY_OBSTRUCTION_FROZEN; WIDER_PORTS_DRAFT_NOT_REVIEWED",
  "exact_profile_context": {
    "bytes": 7816,
    "sha256": "aa03a99b7e45e7118f2833da84d28e1e51131da48b5c063caff7fc91e8cda259",
    "git_blob": "89eb26fecc9c71df48e497f8afebc68a1618f818",
    "genuine_read": true,
    "full_readback": true,
    "reader": 387
  },
  "earlier_dependencies": {
    "growing_prefix_source": {
      "bytes": 3238,
      "sha256": "ba2baa6eee0c72c9203abf117c0a5b19925e9c0e414eabe7a19a481a15053899",
      "git_blob": "93bbb36869f08c44b2a2aaa2d3403a62925822ea",
      "genuine_read": true,
      "full_readback": true,
      "reader": 387
    },
    "growing_prefix_peer": "7b6d5eab36f381dd596e9624fbe8c147e23d1701",
    "NG249_source": {
      "bytes": 4859,
      "sha256": "1df23756b148f427dcfec6c559b4a8c3d844ed4996f363b9bac42c35171acc12",
      "git_blob": "c85ca941ddcce6f914ad8e6d08816e72722e210e",
      "genuine_read": true,
      "full_readback": true,
      "reader": 387
    },
    "NG249_peer": "7aa068d4caf7203c629ea24fa3d736271d4956fd"
  },
  "aliases": {
    "E": "nextColumns G W",
    "L": "W+1",
    "Q": "nextColumns E L",
    "D": "nextColumns Q L",
    "a": "carry E (L-4)",
    "b": "carry Q (L-4)"
  },
  "premises": "At index3, E/Q lower00, E/Q current reflected11, E/Q nongrowth, actual admissible E/Q and E3 in14..16. The SAME growing prefix gives E3+2=G3.",
  "correlated_rows": [
    {
      "G3": 16,
      "E3": 14,
      "Q3": "9",
      "D3": "9",
      "E_lower4": 1,
      "Q_lower4": 0,
      "a": 1,
      "b": 1
    },
    {
      "G3": 17,
      "E3": 15,
      "Q3": "10+a",
      "D3": "2*a+b",
      "E_lower4": 1,
      "Q_lower4": 1,
      "a": "free0..1",
      "b": "free0..1"
    },
    {
      "G3": 18,
      "E3": 16,
      "Q3": "12+a",
      "D3": "4+2*a+b",
      "E_lower4": 1,
      "Q_lower4": 1,
      "a": "free0..1",
      "b": "free0..1"
    }
  ],
  "next_position_conditional": "The E3fourteen row supplies lower(E,Q)at4=(1,0) and reflected(E,Q)at4=(1,1). With the actual guard at4, the separate draft nongrowing_lower_one_zero_guarded_range gives14<=E4<=16. This extra guard is explicit.",
  "growing_relation": "Under the SAME G prefix and G3>=16, strict4<W follows internally; Gcarry4=1, Gback3=1, and E4+9+10*Gcarry5=G4+G3+Gback4.",
  "priority_result": {
    "source": {
      "bytes": 4175,
      "sha256": "c0c33d184ad013fbdceee9278f7cbc6b5d44a0778f1f090fd90da316a1ffa455",
      "git_blob": "c89ee503ec6a8e1ee32c0398fa3163ab7ee29eaf",
      "genuine_create": true,
      "full_readback": true,
      "reader": 387
    },
    "audit": {
      "bytes": 946,
      "sha256": "a12b05debce58c6580bd24d3be04ed23774b151f3c773f1d54b007c547f4cfd0",
      "git_blob": "e7e92761ad14002bf44002c46c33a236e08009d8",
      "genuine_create": true,
      "full_readback": true,
      "reader": 387
    },
    "author_report": {
      "bytes": 32326,
      "sha256": "b7f9706800395a2cccdc6bf7badfaf81c23eee6792c8f8a78d4b37d2f20549a1",
      "git_blob": "f0556461ab1a42d5966f48563bf894e6bae7e734",
      "genuine_create": true,
      "full_readback": true,
      "reader": 387
    },
    "statement": "For G3seventeen and G4nine, E4=7+Gback4 is7/8 while Ecarry4=1; the actual E4 DoubleLowGuard yieldsFalse."
  },
  "unselected_draft": {
    "bytes": 8607,
    "sha256": "6e891a04f81b59e4af107fb0729b2bc3f8c07766c8264ea63c7c9ce080ac1374",
    "git_blob": "d5795884ea21549a10ef98d01303948693ee94fe",
    "genuine_create": true,
    "full_readback": true,
    "reader": 387
  },
  "draft_status": "Complete Lean proof text saved, but no audit construction, comparison, independent review or native run of the wider three-public draft was performed.",
  "limitations": [
    "No local assignment is promoted to an admissible-array or actual196 existence claim.",
    "No unconstrained global exclusion is drawn from the scalar rows.",
    "The priority full9 needs independent source review and native review in their separate routes."
  ],
  "no_old_table_or_native_replay": true
}
