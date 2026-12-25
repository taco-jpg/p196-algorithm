{
  "schema": "serotine90-state21-source-neighbours-diagnostic-repair-v1",
  "status": "SOURCE_ONLY_REPAIR_PENDING_CANONICAL_RETRY",
  "module": "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours",
  "source_before": "5808d6c9e8c64bf4f4c779aa2fe6633d45d5de96",
  "source_after": "1a697e7d6fec2473d9a9340e5da396d29e63c88d",
  "source_after_bytes": 12299,
  "actual_failed_source_commit": "9771033e0caa78fd8c83c2bf20677f4b4bb3cafc",
  "actual_failed_run": 51691528935,
  "actual_failed_job": 159790863524,
  "actual_log_git_blob": "67a2c8607afe3d6c1377c97f1aefa9cbbb750cdd",
  "diagnostics": [
    {
      "original_line": 67,
      "error": "hb simplified to b=(9+v)/10 because the finite result carried a reducible Fin.val expression, not the explicit Nat rewrite pattern.",
      "repair": "Give the existing finite conclusion the explicit type v=0; use that equality in the same simpa only."
    },
    {
      "original_line": 141,
      "error": "The Fin2 zero selector remained an if-expression after simpa only [hrB].",
      "repair": "Add its exact closed Nat-valued selector equality by rfl and simplify with that fact plus hrB."
    },
    {
      "original_line": 145,
      "error": "The Fin2 one selector remained an if-expression after simpa only [hrB].",
      "repair": "Add its exact closed Nat-valued selector equality by rfl and simplify with that fact plus hrB."
    }
  ],
  "exact_replacements": [
    {
      "before": "  have hb0 : b = 0 := by simpa only [hG9, hv0] using hb",
      "after": "  have hv0_nat : v = 0 := hv0\n  have hb0 : b = 0 := by simpa only [hG9, hv0_nat] using hb"
    },
    {
      "before": "    have hf := second_neighbour_finite (0 : Fin 2)\n      ⟨B, Nat.lt_succ_of_le hB⟩ ⟨s, Nat.lt_succ_of_le hs⟩ hsmall0 hallowed\n    simpa only [hrB] using hf",
      "after": "    have hf := second_neighbour_finite (0 : Fin 2)\n      ⟨B, Nat.lt_succ_of_le hB⟩ ⟨s, Nat.lt_succ_of_le hs⟩ hsmall0 hallowed\n    have hselector : (if (0 : Fin 2).val = 0 then (5 : Nat) else 14) = 5 := rfl\n    simpa only [hselector, hrB] using hf"
    },
    {
      "before": "    have hf := second_neighbour_finite (1 : Fin 2)\n      ⟨B, Nat.lt_succ_of_le hB⟩ ⟨s, Nat.lt_succ_of_le hs⟩ hsmall0 hallowed\n    simpa only [hrB] using hf",
      "after": "    have hf := second_neighbour_finite (1 : Fin 2)\n      ⟨B, Nat.lt_succ_of_le hB⟩ ⟨s, Nat.lt_succ_of_le hs⟩ hsmall0 hallowed\n    have hselector : (if (1 : Fin 2).val = 0 then (5 : Nat) else 14) = 14 := rfl\n    simpa only [hselector, hrB] using hf"
    }
  ],
  "unchanged": {
    "public_theorem_headers": true,
    "imports": true,
    "finite_tables_and_decide_proofs": true,
    "scoped_synthInstance_maxSize": true,
    "global_resource_options": true,
    "full_physical_wrapper": true,
    "ordered_two_public_audits": true
  },
  "static_check": "Reversing these three exact replacements reproduces the original source byte-for-byte.",
  "native_compiler_invocations": 0,
  "branch_or_ref_mutations": 0,
  "gate_scope_change": false,
  "new_mathematical_results": 0,
  "dependency_status": "NextColumn461de built in the failed original run but received no official replay. Its original seven build products remain pending first replay and are not edited or independently rebuilt by this repair.",
  "review": "Independent narrow source review by zero_gap_review: PASS. Exactly the three actual diagnostic sites changed; hv0_nat supplies the Nat rewrite; both finite selectors reduce by rfl and match the subst A goals. Public headers, tables, imports/options and complete physical suffix remain unchanged. Native/ref0.",
  "canonical_acceptance": "Pending. The failed source and error-recovery sorryAx output supply no mathematical acceptance."
}
