# Low fourth-column high-second cut

Candidate theorem: for actual canonical orbit196 rows of width W≥5, binary b/c, the prefix [10,13,6+9b,4+9c] is impossible.

The same actual predecessor at each step is forced nongrowing:

[10,13,6+9b,4+9c] ← [5,6,13+4b,1+10b+5c] ← [2,13,6+2b,5b+3c] ← [1,6,13+b,2b+c].

The last fourth column is at most3. Retained Task49 arguments require at least7 when b=0 和 at least8 when b=1. Clock positivity follows from the existing canonical width estimate; all three predecessor witnesses remain at the original width. The final scalar uses high carry b*c, with b=c=0 inconsistent already.

This cut is needed after the complementary Task52 b0/c0 NG chain reaches [1,5,10,10], whose growing predecessor is [10,4+9a,6+9b,4+9c]. The current source closes a=1; the full four-step return theorem is still being written. R134 owns the disjoint third7/16 continuation.

27 private utility declarations are literal Task49 source. Three new scalar lemmas have explicit binary cases followed by omega. Their12 cases/912 bounded states were checked once, with11 satisfying assignments 和 no counterexample. This is computational evidence; the Lean source has not yet compiled. No accepted proof, prior scalar suite, original log, or object was replayed.
