# Saved forward/backward intersection

Experimental data check; no new Lean-verified mathematical result.
P196 remains unresolved.

The exact saved forward window2 contains169956 states. The exact saved
backward window3 contains131741 states. Comparing the13 normalized physical
ports at forward grammar states2 through6 gives exactly five matches.
They are precisely the five closing nodes already known from the forward
search:34834,34862,34900,34932 and169932. All are backward terminal roots,
not newly discovered positive-depth predecessors. This check found no
additional shared state in these two partial snapshots.

The recorded representative zero lengths are10,10,10,10 and14. These are
derived from stored shortest-path depths. They do not bound all possible
walk lengths and do not justify removing any terminal root. The complete
backward search and any needed residue certification remain open.

Existing Lean work is reused. The fifth concrete control is represented
by BThirteenthCenterControl (sourceb46b6db8), whose full17-endpoint native
verification is pending. BThirteenthSavedWidth22Core (sourcec69d090b)
concerns only the previously displayed finite core. The SAME-original-word
inverse interfaces are preserved in checkpoint
cb49d862b47ecd0a40580c5ce38aab89e1a1ae12. This extraction does not prove
that either partial graph is complete.

The script imports no physical generator and evaluates no numerical orbit.
It reconstructs already reviewed forward binary streams from committed
additions, then checks their exact prior hashes. The backward input is the
immutable window3 snapshot with raw SHA256
109beb2084bcb4a8e9f8e052fd226e1e8d4ae62dd03d6037c1c83cc3194b07be.
Two failed SQLite transports are preserved. The successful read changes
only the private in-memory SQLite journal-version header bytes18 and19
from2 to1 after verifying every original snapshot byte. No original file,
database page payload, graph row or active search cursor is changed.

Detailed matches, input hashes, observed resource usage and limitations
are recorded in receipt.json and matches.json. Further ancestor-closure
work must coordinate with the active backward-search owner and reuse
existing query answers.
