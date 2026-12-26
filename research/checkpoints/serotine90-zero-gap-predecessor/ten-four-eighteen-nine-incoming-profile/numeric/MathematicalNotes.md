{
  "schema": "p196-ten-four-eighteen-nine-incoming-numeric-notes-v1",
  "status": "SOURCE_ONLY_NATIVE_PENDING",
  "scope": "One genuine incoming step into a supplied canonical10/4/18/9 target, and its actual196 specialization at k≥1.",
  "source_git_blob": "bc23388c86253756654f3a700f5020d77d2904ce",
  "mathematical_correspondence": [
    {
      "item": "Exact numeric input",
      "evidence": "The supplied hd represents orbit n1. Unfolding the public orbit definition at1 gives Canonical(step n) d L without changing d or L."
    },
    {
      "item": "Predecessor existence",
      "evidence": "Public canonical_exists on n>0 constructs canonical digits a and width V. v is definitionally columnSum a V; public canonical_admissible proves its admissibility."
    },
    {
      "item": "Same numeric successor",
      "evidence": "Public representation_next supplies canonical e for step n and every successor paired column. Both e and d represent the same step n."
    },
    {
      "item": "Exact target width",
      "evidence": "Two decimalLength_of_canonical equalities yield nextWidth v V = L."
    },
    {
      "item": "Preserved supplied target",
      "evidence": "same_width_step_eq_iff_pair_sums applied to the same number step n gives pair equality between d and e. Its transitivity with representation_next yields the full finite join for d at the original L."
    },
    {
      "item": "Single raw-profile application",
      "evidence": "The unchanged full8 raw953e endpoint receives v,V,hv, the derived target width premise and four exact transported output values. It returns all15 original fields."
    },
    {
      "item": "Width conclusions",
      "evidence": "Raw nongrowth makes nextWidth v V definitionally V. Hence V=L, and the returned9≤V also gives9≤L. No source-width premise is added."
    },
    {
      "item": "Actual time",
      "evidence": "For hk:1≤k, Nat subtraction gives k−1+1=k. Public orbit_add identifies the one-step orbit of orbit196(k−1) with orbit196k. orbit_positive supplies the predecessor positivity."
    }
  ],
  "witness_count": 3,
  "output_conjunct_count": 22,
  "constructor_binding": [
    {
      "index": 1,
      "field": "canonical_predecessor",
      "type": "Canonical n a V",
      "binding": "ha"
    },
    {
      "index": 2,
      "field": "paired_row_identity",
      "type": "v = columnSum a V",
      "binding": "rfl"
    },
    {
      "index": 3,
      "field": "admissibility",
      "type": "Admissible V v",
      "binding": "hv"
    },
    {
      "index": 4,
      "field": "source_target_width",
      "type": "V = L",
      "binding": "hVL"
    },
    {
      "index": 5,
      "field": "successor_target_width",
      "type": "nextWidth v V = L",
      "binding": "hW"
    },
    {
      "index": 6,
      "field": "full_supplied_target_join",
      "type": "∀ i, i < L → columnSum d L i = nextColumns v V i",
      "binding": "hjoin"
    },
    {
      "index": 7,
      "field": "source_width_four",
      "type": "4 ≤ V",
      "binding": "hV"
    },
    {
      "index": 8,
      "field": "source_width_nine",
      "type": "9 ≤ V",
      "binding": "hV9"
    },
    {
      "index": 9,
      "field": "target_width_nine",
      "type": "9 ≤ L",
      "binding": "by omega"
    },
    {
      "index": 10,
      "field": "nongrowth",
      "type": "carry v V = 0",
      "binding": "hNG"
    },
    {
      "index": 11,
      "field": "coefficient_zero",
      "type": "v 0 = 5",
      "binding": "hv0"
    },
    {
      "index": 12,
      "field": "coefficient_one",
      "type": "v 1 = 2",
      "binding": "hv1"
    },
    {
      "index": 13,
      "field": "coefficient_two",
      "type": "v 2 = 9",
      "binding": "hv2"
    },
    {
      "index": 14,
      "field": "coefficient_three",
      "type": "v 3 = 4",
      "binding": "hv3"
    },
    {
      "index": 15,
      "field": "low_one",
      "type": "carry v 1 = 0",
      "binding": "hl1"
    },
    {
      "index": 16,
      "field": "low_two",
      "type": "carry v 2 = 0",
      "binding": "hl2"
    },
    {
      "index": 17,
      "field": "low_three",
      "type": "carry v 3 = 0",
      "binding": "hl3"
    },
    {
      "index": 18,
      "field": "low_four",
      "type": "carry v 4 = 0",
      "binding": "hl4"
    },
    {
      "index": 19,
      "field": "reflected_one",
      "type": "carry v (V - 1) = 0",
      "binding": "hh1"
    },
    {
      "index": 20,
      "field": "reflected_two",
      "type": "carry v (V - 2) = 0",
      "binding": "hh2"
    },
    {
      "index": 21,
      "field": "reflected_three",
      "type": "carry v (V - 3) = 0",
      "binding": "hh3"
    },
    {
      "index": 22,
      "field": "reflected_four",
      "type": "carry v (V - 4) = 1",
      "binding": "hh4"
    }
  ],
  "raw_profile_field_binding": [
    "hV",
    "hV9",
    "hNG",
    "hv0",
    "hv1",
    "hv2",
    "hv3",
    "hl1",
    "hl2",
    "hl3",
    "hl4",
    "hh1",
    "hh2",
    "hh3",
    "hh4"
  ],
  "template_reuse": {
    "canonical_transport_source": "283af19b1ba86c026d60653ea7338b9a14a1f2cc",
    "full_transport_block": "  obtain ⟨a, V, ha⟩ := DecimalDigits.canonical_exists n hn\n  let v : Nat → Nat := columnSum a V\n  have hv : Admissible V v :=\n    NormalizationBridge.canonical_admissible n a V ha\n  obtain ⟨e, he, hrep⟩ := FoldedDecimal.representation_next\n    n a v V ha (fun _ _ => rfl)\n  have hW : nextWidth v V = L :=\n    (DecimalQuantitativeMass.decimalLength_of_canonical\n      (step n) e (nextWidth v V) he).symm.trans\n        (DecimalQuantitativeMass.decimalLength_of_canonical (step n) d L hdStep)\n  rw [hW] at he hrep\n  have hsame : ∀ i, i < L → columnSum d L i = columnSum e L i :=\n    (ReverseAddInverse.same_width_step_eq_iff_pair_sums\n      (step n) (step n) d e L hdStep he).mp rfl\n  have hjoin : ∀ i, i < L → columnSum d L i = nextColumns v V i := by\n    intro i hi\n    exact (hsame i hi).trans (hrep i hi)\n",
    "original_transport_block": "  obtain ⟨a, V, ha⟩ := DecimalDigits.canonical_exists n hn\n  let v : Nat → Nat := columnSum a V\n  have hv : Admissible V v :=\n    NormalizationBridge.canonical_admissible n a V ha\n  obtain ⟨e, he, hrep⟩ := FoldedDecimal.representation_next\n    n a v V ha (fun _ _ => rfl)\n  have hW : nextWidth v V = L :=\n    (DecimalQuantitativeMass.decimalLength_of_canonical\n      (step n) e (nextWidth v V) he).symm.trans\n        (DecimalQuantitativeMass.decimalLength_of_canonical (step n) d L hd)\n  rw [hW] at he hrep\n  have hsame : ∀ i, i < L → columnSum d L i = columnSum e L i :=\n    (ReverseAddInverse.same_width_step_eq_iff_pair_sums\n      (step n) (step n) d e L hd he).mp rfl\n  have hjoin : ∀ i, i < L → columnSum d L i = nextColumns v V i := by\n    intro i hi\n    exact (hsame i hi).trans (hrep i hi)\n",
    "only_local_edits": "Two occurrences of the hypothesis name hd become hdStep; proof statements and public Foundation calls remain exact.",
    "actual_orbit_add_application_source": "51674ac49fd926b3cdd62649a6c601e46b3fb310"
  },
  "boundaries": [
    "Numeric n>0 is explicit; no ancestor witness is a caller premise.",
    "Actual k=1 is included; the predecessor is the actual initial196 row.",
    "The supplied target width≥4 remains the only caller width premise.",
    "The width3 growing-predecessor case is handled by the unchanged generic raw953e theorem.",
    "No four-incoming return, target occurrence, global orbit result or native acceptance is asserted."
  ],
  "dependencies": [
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile",
      "source_git_blob": "953e2a9c29e662ca596912aa62629669be44cda3",
      "api_git_blob": "b42d3c0ef4b4b295065bef7f563e5d807201f4bd",
      "independent37_index": "c9e3aef6b85a5043658adc2c45d87745c1c35493",
      "status": "SOURCE_REVIEWED_NATIVE_PENDING"
    },
    {
      "module": "P196.Foundations.LychrelDigitSums",
      "source_git_blob": "8a865176625283648a8a20dd2411ed77670eb0a2",
      "status": "ACCEPTED"
    }
  ],
  "gate_scope": "Separate next-source packet; not included in the frozen ten-target combined10599 host.",
  "actions": {
    "new_enumerations": 0,
    "new_graphs": 0,
    "new_census": 0,
    "lean_invocations": 0,
    "python_invocations": 0,
    "provider_acquisitions": 0,
    "ref_changes": 0
  }
}
