# Reproduce static checks only

Load the text files in this directory into an object keyed by relative path, then call reproduceSourcePacket(files) from reproduce.js.

Expected: 101 PASS / 0 and exact_serialized_result=true. It authenticates source, audit, full public type, twelve literal donors, saved accepted-source ties, source assembly, and displayed SAME-row/width/cut contracts.

The reproducer does not execute check_new_scalars.js. That file preserves the two new growing diagnostics executed once; all seven satisfying rows and the 228-assignment result are saved in NEW_SCALAR_DIAGNOSTICS.json.

No Lean, native validator, production intake, original endpoint, binary reader, ref mutation or accepted proof is executed. Static PASS is not native acceptance. Both source/audit origins remain the same paired commit.
