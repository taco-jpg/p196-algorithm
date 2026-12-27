# Even B-return upper-carry extension

P196 UNDECIDED. Two source-only Lean drafts with complete full2 audits; native compilation/replay and independent source review remain pending.

For the SAME five-row path, accepted ZeroReach n with n even, two return outputs 11,11 and five binary continuation outputs force the fourth upper carry after the return to zero. This covers every even total gap m=4+n. The accepted BFiveMinimalGapParity.zero_reach_parity theorem is reused directly: no parity invariant is re-proved. The new 18-state,28-path return check leads to11 distinct states, each upper-zero or one of the four old bad roots. The unchanged 7504-byte m=4 finite_certificates supplies their five-column rejection.

The actual attachment keeps the original105 caller, complete prior m=4 result and its SAME f,g,u,v and selected fields. It adds m%2=0 -> carry (columnSum u (L-1)) (L-(m+5))=0. Its width 2*m+9<=L follows from the old parity alternative. physical_zero_reach and physical_five_column are reused. No new predecessor, clock, width, centre, or lasso equality is assumed.

The accepted parity source is original127d7c8bcb4c516e8c68b52479f36c100ad7bc0a, Git359890db1a12e3698a20f2482e719f904c511a9d, SHA f07a63e7087de7abfbe03373fbc62d0da30275770a6ef098d83c1a925d428bc0; original334 retains its genuine native contract. The two m=4 suppliers remain unchanged at checkpoint799a67a823f76d5e435ae9927959cf3a45516667 (core Git e694dde75ebdaf44cb8055af96ca90c2e720113e; actual Git417349becc62afb72cbf264e9c1e9255fcb87402), both native-pending. The physical source is at604839791e8ed9204a2e38e58523e2877688fe50, B_nonfull_general_Y/reference/BFivePhysicalGap.lean.txt, Git178a8e431ce7b24c7da9ee06720985522d2ea9ae.

The original fixed H fixture is unchanged. This necessary condition alone does not prove P196.
