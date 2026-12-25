{
  "schema": "p196-root94-generic2417-prefix-incoming-complete-argument-v1",
  "status": "SOURCE_ONLY_UNCOMPILED",
  "requester": "researcher90",
  "coordination": {
    "serotine_request_events": [
      7245,
      7252
    ],
    "root_issue481_comment": 8048028910,
    "native_owner": "root94 unless explicitly handed off"
  },
  "contract": {
    "module": "P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoFourSeventeenPrefixIncoming",
    "endpoint": "Direct196TenSeventeenSix.SevenOneNineTwoFourSeventeenPrefixIncoming.physical_incoming_two_four_seventeen_prefix",
    "full_declaration": "theorem physical_incoming_two_four_seventeen_prefix\n    (q r : Nat → Nat) (L N : Nat)\n    (ha : Admissible L q) (hs : PhysicalStep q r L N)\n    (hp : Prefix r N 2 4 17) :\n    5 ≤ N ∧ 5 ≤ L ∧ carry q L = 0 ∧ N = L ∧\n    Prefix q L 1 2 8 ∧\n    carry q 0 = 0 ∧ carry q 1 = 0 ∧ carry q 2 = 0 ∧\n    carry q 3 = 0 ∧\n    carry q (L - 1) = 0 ∧ carry q (L - 2) = 0 ∧\n    carry q (L - 3) = 1",
    "ordered_arguments": [
      "q",
      "r",
      "L",
      "N",
      "ha",
      "hs",
      "hp"
    ],
    "argument_count": 7,
    "conclusion_fields": 12,
    "removed_unused_proof_bindings": [
      "  have i3 : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 4) hL4\n",
      "  have f3 := local_facts q L 3 ha i3\n",
      "  have b4 : carry q (L - 4) ≤ 1 := by\n    simpa only [Nat.sub_sub] using f3.high_in_le\n",
      "  have ht3 : carry q (L - 3) = (q 3 + carry q (L - 4)) / 10 := by\n    simpa only [Nat.sub_sub] using f3.high_eq\n"
    ],
    "public_omega_count": 0
  },
  "source": {
    "blob": "90fa2a1743a549d2330ab0ee48e7d672f9d8fcb0",
    "bytes": 6402,
    "sha256": "855ac313392e6f11b5a047fd8f230a036e2c8a72723dbcd325fe7da1a5dc1257",
    "text": "import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\nimport P196.Prefix10171.Branch1279.PhysicalTransport\n\n/-! SOURCE_ONLY_UNCOMPILED.\nGeneric Prefix2417 inversion requested by researcher90.\nOnly the supplied three-coefficient prefix is assumed. The actual\nnongrowing predecessor and its true carry row are retained.\nExtracted from the reviewed241715 proof prefix; frozen sources unchanged. -/\n\nnamespace Direct196TenSeventeenSix.SevenOneNineTwoFourSeventeenPrefixIncoming\n\nopen DecimalDigits FoldedDecimal DecimalPrefixObstruction\n  P196.Prefix10171.Branch1279Transport\n\nset_option autoImplicit false\nset_option Elab.async false\n\nprivate theorem input_width_four (L N c : Nat)\n    (_hw : N = if c = 0 then L else L + 1) (_hN : 5 ≤ N) : 4 ≤ L := by\n  split at _hw <;> omega\n\nprivate theorem nonzero_bit (c : Nat) (_hc : c ≤ 1) (_hn : c ≠ 0) :\n    c = 1 := by\n  omega\n\nprivate theorem growing_outer_two (x c h : Nat) (_hh : h ≤ 1)\n    (_ht : (x + h) / 10 = 1) (_he : 2 + 10 * c = x + 1) :\n    x = 11 ∧ c = 1 := by\n  omega\n\nprivate theorem growing_second_fixed (a x h b : Nat)\n    (_ha1 : 1 ≤ a) (_ha7 : a ≤ 7) (_hh : h ≤ 1) (_hb : b ≤ 1)\n    (ht : h = (x + b) / 10)\n    (he : a + 2 = (x + 1) % 10 + (11 + h) % 10) :\n    (x = a ∧ h = 0) ∨ (x = a + 9 ∧ h = 1) := by\n  by_cases h0 : h = 0\n  · rw [h0] at ht he\n    change a + 2 = (x + 1) % 10 + 1 at he\n    have hx : x = a := by omega\n    exact Or.inl ⟨hx, h0⟩\n  · have h1 : h = 1 := by omega\n    rw [h1] at ht he\n    change a + 2 = (x + 1) % 10 + 2 at he\n    have hx : x = a + 9 := by omega\n    exact Or.inr ⟨hx, h1⟩\n\nprivate theorem two_eleven_delay_bound (o x l a h : Nat)\n    (ha : a = 2 ∨ a = 11) (_hh : h ≤ 1)\n    (he : o = (x + l) % 10 + (a + h) % 10) : o ≤ 12 := by\n  have hr := Nat.mod_lt (x + l) (by decide : 0 < 10)\n  rcases ha with rfl | rfl\n  · have hm : (2 + h) % 10 = 2 + h := by omega\n    rw [hm] at he\n    omega\n  · have hm : (11 + h) % 10 = 1 + h := by omega\n    rw [hm] at he\n    omega\n\nprivate theorem odd_zero_quotient (a x h : Nat) (_hh : h ≤ 1)\n    (ht : (x + h) / 10 = 0)\n    (he : 2 * a + 1 = x % 10 + (x + h) % 10) :\n    x = a ∧ h = 1 := by\n  have hs : x + h < 10 := by omega\n  have hx : x < 10 := by omega\n  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hs] at he\n  exact ⟨by omega, by omega⟩\n\ntheorem physical_incoming_two_four_seventeen_prefix\n    (q r : Nat → Nat) (L N : Nat)\n    (ha : Admissible L q) (hs : PhysicalStep q r L N)\n    (hp : Prefix r N 2 4 17) :\n    5 ≤ N ∧ 5 ≤ L ∧ carry q L = 0 ∧ N = L ∧\n    Prefix q L 1 2 8 ∧\n    carry q 0 = 0 ∧ carry q 1 = 0 ∧ carry q 2 = 0 ∧\n    carry q 3 = 0 ∧\n    carry q (L - 1) = 0 ∧ carry q (L - 2) = 0 ∧\n    carry q (L - 3) = 1 := by\n  have har := physical_step_admissible q r L N ha hs\n  have hN5 := prefix_width_ge_five r N 2 4 17 har hp\n    (by decide) (by decide)\n  have hL4 : 4 ≤ L := input_width_four L N (carry q L) hs.1 hN5\n  have i0 : 0 < L := Nat.lt_of_lt_of_le (by decide : 0 < 4) hL4\n  have i1 : 1 < L := Nat.lt_of_lt_of_le (by decide : 1 < 4) hL4\n  have i2 : 2 < L := Nat.lt_of_lt_of_le (by decide : 2 < 4) hL4\n  have f0 := local_facts q L 0 ha i0\n  have f1 := local_facts q L 1 ha i1\n  have f2 := local_facts q L 2 ha i2\n  have b0 := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)\n  have b1 := carry_bounded q L ha.2.2.1 (L - 1) (Nat.sub_le _ _)\n  have b2 := carry_bounded q L ha.2.2.1 (L - 2) (Nat.sub_le _ _)\n  have b3 := carry_bounded q L ha.2.2.1 (L - 3) (Nat.sub_le _ _)\n  have ht0 : carry q L = (q 0 + carry q (L - 1)) / 10 := by\n    simpa only [Nat.sub_zero] using f0.high_eq\n  have ht1 : carry q (L - 1) = (q 1 + carry q (L - 2)) / 10 := by\n    simpa only [Nat.sub_sub] using f1.high_eq\n  have ht2 : carry q (L - 2) = (q 2 + carry q (L - 3)) / 10 := by\n    simpa only [Nat.sub_sub] using f2.high_eq\n  have hn0 : nextColumns q L 0 = 2 :=\n    (hs.2 0 (Nat.lt_of_lt_of_le (by decide : 0 < 5) hN5)).symm.trans hp.2.1\n  have hn1 : nextColumns q L 1 = 4 :=\n    (hs.2 1 (Nat.lt_of_lt_of_le (by decide : 1 < 5) hN5)).symm.trans hp.2.2.1\n  have hz : carry q L = 0 := by\n    by_cases hz0 : carry q L = 0\n    · exact hz0\n    · have hg : carry q L = 1 := nonzero_bit _ b0 hz0\n      have hout := next_column_overflow_outer q L ha.1 hg\n      rw [hn0] at hout\n      rw [hg] at ht0\n      obtain ⟨hq0, hl1⟩ := growing_outer_two\n        (q 0) (carry q 1) (carry q (L - 1)) b1 ht0.symm hout\n      have he1 : r 1 = (q 1 + carry q 1) % 10 +\n          (q 0 + carry q (L - 1)) % 10 := by\n        simpa only [Nat.sub_zero] using\n          physical_growth_shifted q r L N 0 hs ha hg i1\n      rw [hp.2.2.1, hq0, hl1] at he1\n      have hSecond := growing_second_fixed 2 (q 1) (carry q (L - 1))\n        (carry q (L - 2)) (by decide) (by decide) b1 b2 ht1 he1\n      have hq1 : q 1 = 2 ∨ q 1 = 11 := by\n        rcases hSecond with ⟨h2, _⟩ | ⟨h11, _⟩\n        · exact Or.inl h2\n        · exact Or.inr h11\n      have he2 : r 2 = (q 2 + carry q 2) % 10 +\n          (q 1 + carry q (L - 2)) % 10 := by\n        simpa only [Nat.sub_sub] using\n          physical_growth_shifted q r L N 1 hs ha hg i2\n      rw [hp.2.2.2] at he2\n      have hb := two_eleven_delay_bound 17 (q 2) (carry q 2)\n        (q 1) (carry q (L - 2)) hq1 b2 he2\n      exact False.elim ((by decide : ¬ (17 ≤ 12)) hb)\n  have hw : N = L := hs.1.trans (by simp [nextWidth, hz])\n  have hL5 : 5 ≤ L := hw ▸ hN5\n  have h0 := even_no_overflow_inverse q L 0 1 ha i0 hz rfl\n    (by simpa only [Nat.sub_zero] using hz) hn0\n  have hh1 : carry q (L - 1) = 0 := by\n    simpa only [Nat.sub_zero] using h0.2.2\n  have h1 := even_no_overflow_inverse q L 1 2 ha i1 hz h0.2.1 hh1 hn1\n  have hh2 : carry q (L - 2) = 0 := by\n    simpa only [Nat.sub_sub] using h1.2.2\n  rw [hh2] at ht2\n  have he2 : r 2 = (q 2 + carry q 2) % 10 +\n      (q 2 + carry q (L - 3)) % 10 := by\n    simpa only [Nat.sub_sub] using physical_nongrowth q r L N 2 hs ha hz i2\n  rw [hp.2.2.2, h1.2.1, Nat.add_zero] at he2\n  obtain ⟨hq2, hh3⟩ :=\n    odd_zero_quotient 8 (q 2) (carry q (L - 3)) b3 ht2.symm he2\n  have hl3 : carry q 3 = 0 := by\n    change (q 2 + carry q 2) / 10 = 0\n    rw [hq2, h1.2.1] <;> decide\n  have hpq : Prefix q L 1 2 8 :=\n    ⟨Nat.le_trans (by decide : 3 ≤ 5) hL5, h0.1, h1.1, hq2⟩\n  exact ⟨hN5, hL5, hz, hw, hpq, rfl, h0.2.1, h1.2.1,\n    hl3, hh1, hh2, hh3⟩\n\nend Direct196TenSeventeenSix.SevenOneNineTwoFourSeventeenPrefixIncoming\n"
  },
  "audit": {
    "blob": "17151c6c8235b1fcc489f42c89e575899958e319",
    "bytes": 1049,
    "sha256": "f351d7217b774419aaead32d1fda800c5b56ff7c8d2e4b7cd5a040fc967b4deb",
    "text": "import P196.Direct196Nongrowth.TenSeventeenSixSevenOneNineTwoFourSeventeenPrefixIncoming\n\nopen DecimalDigits FoldedDecimal DecimalPrefixObstruction\n  P196.Prefix10171.Branch1279Transport\n\nset_option autoImplicit false\nset_option Elab.async false\n\nexample\n    (q r : Nat → Nat) (L N : Nat)\n    (ha : Admissible L q) (hs : PhysicalStep q r L N)\n    (hp : Prefix r N 2 4 17) :\n    5 ≤ N ∧ 5 ≤ L ∧ carry q L = 0 ∧ N = L ∧\n    Prefix q L 1 2 8 ∧\n    carry q 0 = 0 ∧ carry q 1 = 0 ∧ carry q 2 = 0 ∧\n    carry q 3 = 0 ∧\n    carry q (L - 1) = 0 ∧ carry q (L - 2) = 0 ∧\n    carry q (L - 3) = 1 :=\n  Direct196TenSeventeenSix.SevenOneNineTwoFourSeventeenPrefixIncoming.physical_incoming_two_four_seventeen_prefix\n    (q := q) (r := r) (L := L) (N := N) (ha := ha) (hs := hs) (hp := hp)\n\n#check Direct196TenSeventeenSix.SevenOneNineTwoFourSeventeenPrefixIncoming.physical_incoming_two_four_seventeen_prefix\n#print axioms Direct196TenSeventeenSix.SevenOneNineTwoFourSeventeenPrefixIncoming.physical_incoming_two_four_seventeen_prefix\n"
  },
  "provenance": {
    "template_source": "c596365fe761d788cee69a36a45fb399763358fa",
    "template_argument": "30f9eae779ab86e25507f17363406ce8d20c6fe3",
    "template_review": "f7261f6545756466f479735c40c9effb7eddd214",
    "checks": {
      "six_private_helpers_exact": true,
      "retained_proof_prefix_exact": true,
      "no_fourth_premise": true,
      "public_omega_zero": true,
      "full_seven_arguments": true
    },
    "removed_unused_fourth_bindings": [
      "  have i3 : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 4) hL4\n",
      "  have f3 := local_facts q L 3 ha i3\n",
      "  have b4 : carry q (L - 4) ≤ 1 := by\n    simpa only [Nat.sub_sub] using f3.high_in_le\n",
      "  have ht3 : carry q (L - 3) = (q 3 + carry q (L - 4)) / 10 := by\n    simpa only [Nat.sub_sub] using f3.high_eq\n"
    ],
    "frozen_template_unchanged": true
  },
  "mathematical_statement": "Every admissible PhysicalStep q r L N with Prefix r N 2 4 17 has N=L>=5, total source carry0, Prefix q L 1 2 8, low carries0..3 all0, and reflected carries1..3 equal0,0,1. No fourth coefficient premise is present.",
  "argument": {
    "width": "Output admissibility and the distinct prefix coefficients imply output width>=5, hence source width>=4.",
    "growth_exclusion": "A growing edge would force q0=11 and q1=2 or11. The exact shifted third output is then at most12, contrary to supplied outputthird17.",
    "nongrowth_inverse": "The accepted even-no-overflow inverse at indices0 and1 gives q0=1,q1=2 and their zero carries. The true third quotient and output give q2=8, reflectedcarry3=1 and lowcarry3=0.",
    "use": "This single public type applies to fourth11/14/15/17 without requiring any fourth value. It preserves the same supplied q,r and PhysicalStep."
  },
  "imports": [
    "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction",
    "P196.Prefix10171.Branch1279.PhysicalTransport"
  ],
  "native_scope_if_verified_separately": {
    "fresh_modules": 1,
    "endpoints": 1,
    "arguments": 7,
    "original_imports": 3,
    "closed_project_modules": 4
  },
  "limits": [
    "Uncompiled until actual original receipts pass.",
    "The eight-input template is not applied without its fourth premise; its actual independent proof prefix is extracted.",
    "No whole-word realization or original196 exclusion is asserted."
  ]
}
