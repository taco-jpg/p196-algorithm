# Fixed-Q reverse history, depth nine

Status: computational certificate; Lean completeness and replay remain unproved.

The exact 30-column target is retained in CERTIFICATE.json. The exhaustive implemented predecessor search visits 586 depth-tagged rows, 585 edges and 13749 local recursion states. It reaches no depth-zero row. Candidate enumeration is untruncated. The full graph, rather than just the counts, is preserved here. Both growth alternatives and both center parities are enumerated; every returned predecessor is checked by the forward recurrence. Those implementation checks do not establish formal completeness.

The precise future obligation is to prove that the implemented two-ended carry recurrence enumerates every admissible predecessor, then formally replay this finite closure. A theorem for this single full word must not be generalized to all rows sharing its outer prefix or all widths.

The separate EightAncestorEighteenResidueZeroWitness source uses a depth-eight history and reuses an accepted numeric tail. Its oldest row starts [1,10,3]. Copying that row at spacings34,35,40,46 produces no predecessor; these are exploratory computational results only. The apparent width-independent three-column obstruction requires its own Lean proof if used.

Root95 is examining prefix-only histories next, to determine which part of the nine-depth obstruction comes from the fixed center. R134 independently audits inverse completeness without repeating this search. Original decimal196 remains undecided; no actual196 attachment is asserted.
