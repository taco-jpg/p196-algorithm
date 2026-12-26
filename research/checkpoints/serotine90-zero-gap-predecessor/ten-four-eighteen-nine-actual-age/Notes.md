{
  "schema": "p196-actual104189-age-author-notes-v1",
  "status": "SOURCE_ONLY_NATIVE_PENDING",
  "mathematical_statement": "For the supplied canonical digits d of orbit196(k), width L≥4, and folded paired prefix10/4/18/9, prove k≥12 and recover the existing complete four-incoming result without an explicit age premise.",
  "proof_steps": [
    {
      "step": 1,
      "source": "Accepted Foundation DecimalWidthGrowth.numeric196_width_bounds k",
      "result": "Some canonical e,W for orbit196(k) satisfies2W≤k+7."
    },
    {
      "step": 2,
      "source": "Accepted DecimalQuantitativeMass.decimalLength_of_canonical",
      "result": "Both canonical representations describe the same natural number, so W=L. Therefore2L≤k+7 for the caller's actual d,L."
    },
    {
      "step": 3,
      "premise": "4≤L",
      "result": "8≤2L≤k+7, hence1≤k."
    },
    {
      "step": 4,
      "source": "bc233 actual196_ten_four_eighteen_nine_incoming_profile",
      "result": "The same supplied d,L target has a genuine canonical predecessor a,V at orbit196(k−1), with9≤V. The output supplies both canonical identity and width bound; neither is assumed."
    },
    {
      "step": 5,
      "source": "The same accepted width upper theorem at k−1",
      "result": "18≤2V≤(k−1)+7. With natural subtraction this forces12≤k."
    },
    {
      "step": 6,
      "source": "9def actual196_ten_four_eighteen_nine_return",
      "result": "Derived12≤k supplies its required4≤k. The complete CanonicalFourIncoming(orbit196(k−4))dL conclusion is retained without changing d or L."
    }
  ],
  "full_telescope": [
    "k : Nat",
    "d : Nat → Nat",
    "L : Nat",
    "hd : Canonical (orbit 196 k) d L",
    "hL : 4 ≤ L",
    "h0 : columnSum d L 0 = 10",
    "h1 : columnSum d L 1 = 4",
    "h2 : columnSum d L 2 = 18",
    "h3 : columnSum d L 3 = 9"
  ],
  "source_preservation": "New module only. Foundation, bc233,9def and every current host/native target remain byte-exact.",
  "scope_limits": [
    "The conclusions are conditional necessary properties of a supplied actual canonical row.",
    "No orbit trajectory was recomputed and no finite state enumeration was performed.",
    "No actual104189 occurrence, termination theorem, control membership or whole-P196 result is asserted.",
    "The two supplier sources remain source-reviewed/native-pending; this new source is uncompiled."
  ],
  "creation": "Complete four-file creation and inverse from empty files; full source, API, literal public types and imported example audit included.",
  "author_checks": "32 pure-JavaScript text, interface, identity, creation/inverse and affine arithmetic checks. This is not Lean elaboration or kernel verification.",
  "actions": {
    "native": 0,
    "compiler": 0,
    "kernel_replay": 0,
    "finite_census": 0,
    "provider_archive": 0,
    "provider_log": 0,
    "ref": 0
  }
}
