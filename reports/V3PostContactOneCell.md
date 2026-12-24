# One coherent boundary coefficient rejects the saved post-contact prefix cycle

Verification status: exact finite computation completed; the Lean module is source-complete but awaiting the parent-owned official gate. No compiled status is claimed here.

## Scope

The input is the specified 24-row cycle in
`V3ProtectedFront.PostContactClockAbstract.cycleRows`.
Each row has 37 coefficients. The existing relaxed witness chooses a fresh inward carry at every edge. The refinement retains the next actual coefficient, at index 37, so adjacent edges must agree on this coefficient.

There is no assumption that the retained coefficient repeats after 24 steps. The directed graph includes every phase in `Fin 24`, every coefficient in `Fin 19`, 和 both possible new-cut inward carries. Cycle detection covers arbitrary periods.

The original saved port list is used only to check the input witness. It imposes no restriction on the new 38-cell transition graph.

## Exact finite result

For phase `i`, coefficient `x`, 和 new-cut inward carry `h`, compute the existing
`P8SharpShield.branchPrefix (cycleRows[i] ++ [x]) h`.
Retain an edge exactly when the first 37 output coefficients equal the next saved row. The next state retains output coefficient 37.

- States: 456.
- Branches checked: 912.
- Retained labeled edges: 627.
- Rejected branches: 285.
- Every extended prefix is ready for canonical normalization.
- Every output has length 38.
- Every actual branch has overflow `1 - i % 2`.
- The graph is acyclic.
- Maximum longest-path rank: 13, attained computationally at phase 11 with coefficient 0 or 4.
- Maximum phase-zero rank: 3.

The checked rank decreases strictly on every retained edge. Thus a coherent extension cannot traverse 14 consecutive retained edges from any phase. At the named phase-zero entry, 4 consecutive retained edges are impossible.

The longest relaxed path has successive `(phase, coefficient)` states:
`(11,0), (12,0), (13,6), (14,12), (15,6), (16,13), (17,6), (18,12), (19,9), (20,9), (21,9), (22,18), (23,9), (0,18)`.
Its inward carry is 1 only on the edge from `(15,6)`; all other displayed edges use 0. This is a finite graph witness, without any claim that a single ordinary central word realizes it.

## Lean certificate 和 physical adapter

Module: `lean/P196/V3ProtectedFront/PostContactOneCell.lean`.

The module imports the saved cycle unchanged. The finite checks are divided into 24 kernel batches, one phase per batch. No `native_decide`, `sorry`, `admit`, custom axiom, unchecked dependency, or trusted computation oracle is introduced.

Public endpoints:

| Theorem | Meaning |
| --- | --- |
| `data_checked` | All 912 new-cut branches satisfy readiness, length, actual overflow, rank bounds, 和 strict descent whenever the next row matches. |
| `ordinary_rank_descent` | The exact actual ordinary successor spends rank whenever its first 37 coefficients equal the prescribed next row. |
| `ordinary_cycle_bound` | An actual matching sequence through time T has T ≤ 13; at phase zero, T ≤ 3. |
| `ordinary_cycle_fails` | From a matching initial row, an actual mismatch occurs at a time from 1 through 14. |
| `ordinary_entry_fails` | From the named phase-zero row, an actual mismatch occurs at a time from 1 through 4. |
| `original_cycle_fails` | Every later visit to a saved cycle row in either original source family leaves the prescribed sequence within 14 ordinary steps. |

The generic ordinary endpoints retain `0 < N` 和 the initial fit condition
`76 ≤ (sourceWord N).length`.
The fit is necessary: a bare mirrored 37-cell frame can have a central word of length 0 or 1.

The physical proof obtains a full 38-cell mirrored frame using the established palindromic split of the actual pairword. It then calls the existing `P8SharpShield.branch_factorization`, whose inward carry comes from the complete central word. The bridge `AfterContact.word_iter_actual` identifies this output with the next ordinary number's pairword. The rank reads the actual coefficient at index 37 at both times.

Ordinary digit length does not shrink, by the existing `NoGo.length_digits_step`, so the fit persists. For an original source with positive exterior reserve, the existing `SourceCapture.original_value_capture` already supplies a mirrored prefix of length at least 80; the specialization therefore needs no extra width assumption at a later start time.

The result excludes this particular saved prefix cycle. It neither asserts that the cycle is reached from an original source nor excludes other post-contact trajectories, other cap families, eventual palindromes, or a solution to P196.

## Source pins 和 reproducibility

- Accepted source foundation: `180769d9d2749fa77b8ae7711dadb7da11f83234`.
- Saved cycle witness: `d0eca3df819a3e40e421a2c0b73c78ce3eb04130`.
- Existing abstract cycle Lean source: `5c644140b6790bb0102df4321edeee383cfd94cc`.
- One-cell verifier: `2c935de01c24ab6be2ca4bcb42f55cd8aafe4be8`.
- Full retained edges, ranks, longest path, input hashes: `715afa80daf8c55ca9e522e39697f0ad4a7ffc90`.
- New Lean source: `50e5d697f55b0df9a8e144c76c5b02f7a466aca3`.

Repository destinations:

- Verifier: `calculation/v3_late_refill/verify_post_contact_onecell.py`.
- Result: `research/checkpoints/v3-post-contact-clock-e764/onecell_certificate.json`.
- Saved input witness: `research/checkpoints/v3-post-contact-clock-e764/abstract_cycle_witness.json`.
- Existing branch primitive: `calculation/v3_late_refill/clock_prefix_diagnostic.py`.

Run from the repository root with explicit paths:
```sh
python3 calculation/v3_late_refill/verify_post_contact_onecell.py --witness research/checkpoints/v3-post-contact-clock-e764/abstract_cycle_witness.json --primitive calculation/v3_late_refill/clock_prefix_diagnostic.py --out /tmp/p196_onecell_certificate.json
```
The explicit flags replace the verifier's local sibling-directory defaults. The
preserved result remains in the existing consolidated checkpoint; the command
writes a reproduction to `/tmp`. Only the bounded one-cell refinement is enumerated.
