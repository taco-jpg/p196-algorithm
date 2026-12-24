# LEFT16 and width-bound concrete compile repair

The original hosted prebuild failed on an unqualified function name in Data and an unavailable tactic in the final width theorem.
The exact failed sources, raw job log and printed source/build receipts are retained here.
Data now qualifies the existing carry function; the width proof derives the excluded short-width premise directly before arithmetic.
All mathematical statements, table literals and the other three module bodies remain unchanged.
These repaired sources have not compiled or replayed. No new query, finite-table generation, branch or workflow was run.
