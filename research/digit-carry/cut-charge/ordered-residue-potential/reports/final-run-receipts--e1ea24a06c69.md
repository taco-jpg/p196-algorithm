# Final run receipts

These are local execution receipts, not Lean verification.

Combined head/residue potential: source head_residue_carry_potential.py with time_limit increased from 12 to 60 seconds. Command OPENBLAS_NUM_THREADS=1 python head_residue_carry_potential.py 1 1.

    variables 92 graphs [(4, 17, 76, 22), (40, 19, 760, 220)]
    variables 2736
    constraints (289534, 24804)
    seed 19170 value Time limit reached. (HiGHS Status 13: model_status is Time limit reached; primal_status is None)

The extended solve is UNKNOWN, not a refutation and not a positive certificate.

Independent direct one-step implementation comparison: python check_folded_semantics.py.

    variables 92 graphs [(4, 17, 76, 22), (40, 19, 760, 220)]
    Verified 99,990 individual one-step arithmetic comparisons, not an orbit certificate.
    {(False, 0): 4140, (False, 1): 4950, (True, 0): 40905, (True, 1): 49995}

Every canonical integer 10..99999 was compared with ordinary integer n+reverse_decimal(n), checking folded successor, physical width growth and exact bad-input classification. The flags are (odd width, growth). This verifies implementation agreement on the stated finite input domain only, not all-time avoidance.

No positive seed or Lean theorem was established. Serotine registration returned AGENT_LIMIT and local Lean/lake were absent. Original repository definitions untouched.
