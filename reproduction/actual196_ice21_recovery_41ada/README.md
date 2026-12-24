# Ended ICE21 recovery: frozen audit and saved evidence

This isolated workflow reconstructs the unchanged pinned source packet and downloads the exact ended run artifact. It runs the frozen history auditor on a read-only view excluding only the uncommitted query1870 and final complete journal1869. The final journal is separately checked against its candidate, validation record, and exact logical delta before the unchanged codec applies it. All saved arithmetic and completed probe records are checked and retained. Expected retained count:4935+1870=6805.

No solver, new trajectory probe, native search-state restoration, or main-branch publication occurs. Results and source-bound evidence are published only to the isolated recovery branch and an Actions artifact. The original artifact remains intact. P196 remains unresolved.
