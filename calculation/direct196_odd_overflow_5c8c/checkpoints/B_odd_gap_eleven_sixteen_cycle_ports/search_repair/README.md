# Packed128-port search terminal repair

This narrow repair applies repo_survey's exact top-level span from b1c4ce to the d425e8d2 expanded128-port v2 program. It preserves the v2 root identity check, root-prelude exit accounting, all adjacency loops, the inner capacity test and the packed codec.

Two old failures are reproduced on tiny synthetic graphs: a saved FOUND became CLOSED_NO_PATH while retaining its valid witness; a fully exhausted queue became CAP when resumed at its exact record count. The repaired gates retain FOUND first, and report CAP only when an unprocessed queue remains.

All14 bounded checks pass, including both regressions, prelude length, changed-root rejection, exact record/depth preservation across capacity and depth resumes, all five saved choices and an empty root bridge. These are new program-control checks, not a transfer-graph enumeration or Lean theorem.

No full graph was loaded or advanced. The previous lost frontier remains unsealed and receives no reachability credit. Next search uses the authenticated128 ports and exact saved graph/filter authorities. Any captured path must be expanded into original row witnesses and formalized in Lean before mathematical acceptance. P196 remains undecided.
