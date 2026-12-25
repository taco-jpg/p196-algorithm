{
  "schema": "p196-zero-marker-obstruction-author-notes-v2",
  "status": "COMPLETE_SOURCE_ONLY_NATIVE_PENDING",
  "module": "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction",
  "mathematical_statement": "On the SAME admissible qG→rNG→pNG rows with full widths and joins, ZeroTenOneMarker(q,r,p,L,W,V,j) is impossible for every j<L. Consequently the accepted FirstExit theorem's full original hypotheses imply its thirteen fifth-entry facts and a first FourFourteenNineExit at some5≤s<j with all prior5≤k<s stable.",
  "successor_argument": [
    "At an interior marker j+1<L, set k=j+1. The exact marker supplies q j=0, cq k=0, cq(L-k)≤1, cr k=1, cr(W-k)=1 and cp(V-k)=1.",
    "The actual growing formula is R=r k=(q k)%10+cq(L-k), hence R≤10. Its delayed reflected coefficient is q j; no independent replacement row is introduced.",
    "Let u=cr(W-(k+1))≤1 and v=cp(V-(k+1))≤1. The actual r reflected cut gives1=(R+u)/10. Its nongrowing emission givesP=p k=(R+1)%10+(R+u)%10.",
    "The only scalar cases compatible withR≤10 and the r cut are(R,u,P)=(9,1,0),(10,0,1),(10,1,2). Each forces(P+v)/10=0, contradicting the actual p reflected cut1.",
    "No condition on the output at k appears. No scalar enumeration result is imported as a theorem; the new private scalar lemma uses bounded bits and omega."
  ],
  "boundary_argument": "If j<L and not j+1<L, then j+1=L. The unchanged ZeroTenOneMarker profile states carry q(j+1)=0, contradicting hqG:carry q L=1. Thus the extra interior assumption is unnecessary.",
  "consumer_reuse": "growth_two_nongrowth_nine_prefix_first_exit_or_marker is called exactly once. Its left conjunction is retained as hf unchanged. The exit alternative is returned unchanged; the zero-marker alternative is eliminated by the new public obstruction. All original inputs remain in the same order and all13 facts remain byte-for-byte.",
  "source_status": "No new source was compiled here. Source peer and first canonical compile/replay/full imported audits remain required.",
  "dependencies": [
    {
      "module": "P196.Foundations.LychrelDigitSums",
      "source": "8a865176625283648a8a20dd2411ed77670eb0a2",
      "status": "PREVIOUSLY_ACCEPTED_REUSED"
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport",
      "source": "fd6585b4cca752f7d516b1664fc6fb826897698c",
      "original_run": 51800978345,
      "status": "ACCEPTED_REUSED"
    },
    {
      "module": "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit",
      "source": "140e9db93731752fe16959f1a5ca459cdcd79bbf",
      "original_run": 51803140715,
      "status": "ACCEPTED_REUSED"
    }
  ],
  "no_dependency_on_pending_strip_certificate": true,
  "prior_interior_draft": "2a0c0e89f20fe050a14123907ff3d9de53f0968b",
  "private_interior_proof_body_preserved": true,
  "scalar_sanity": {
    "status": "FINITE_SCALAR_SANITY_ONLY_NATIVE_PENDING",
    "tested": 44,
    "compatible_r_high_cases": [
      {
        "B": 9,
        "u": 1,
        "v": 0,
        "P": 0,
        "pReflected": 0
      },
      {
        "B": 9,
        "u": 1,
        "v": 1,
        "P": 0,
        "pReflected": 0
      },
      {
        "B": 10,
        "u": 0,
        "v": 0,
        "P": 1,
        "pReflected": 0
      },
      {
        "B": 10,
        "u": 0,
        "v": 1,
        "P": 1,
        "pReflected": 0
      },
      {
        "B": 10,
        "u": 1,
        "v": 0,
        "P": 2,
        "pReflected": 0
      },
      {
        "B": 10,
        "u": 1,
        "v": 1,
        "P": 2,
        "pReflected": 0
      }
    ],
    "counterexamples": []
  },
  "limitations": [
    "The surviving4/14/9 exit is not excluded.",
    "No actual196 occurrence, original orbit entry, First228 witness, or global conjecture resolution follows.",
    "The proof does not assert physical realization of arbitrary local carry cases."
  ],
  "audited_endpoints": [
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.growth_two_nongrowth_zero_marker_impossible",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction.growth_two_nongrowth_nine_prefix_has_first_four_exit"
  ],
  "operations": {
    "native": 0,
    "old_proof_reexecution": 0,
    "kernel_replays": 0,
    "workflow_activation": 0,
    "controller_changes": 0,
    "ref_mutations": 0,
    "artifact_payload": 0
  },
  "source": "1b3e147fb60beddef88754bbf02179536955214d",
  "source_readback_exact": true,
  "static_checks": {
    "three_accepted_direct_imports": true,
    "two_public_endpoints": true,
    "two_source_axiom_audits": true,
    "one_new_private_scalar": true,
    "no_forbidden_proof_terms": true,
    "actual_successor_index": true,
    "correct_delayed_high": true,
    "q_zero_and_low_ports": true,
    "exact_r_low_high_ports": true,
    "exact_p_high_port": true,
    "r_bound_ten": true,
    "no_successor_output_premise": true,
    "all_full_joins": true,
    "all_three_admissible_rows": true,
    "explicit_g_ng_ng_clocks": true,
    "consumer_header_full_inverse": true,
    "accepted_first_exit_called_once": true,
    "thirteen_facts_retained": true,
    "finite_scalar_has_no_counterexample": true,
    "no_new_pending_module": true,
    "no_orbit_or_existence_upgrade": true,
    "boundary_last_column_carry_contradiction": true
  }
}
