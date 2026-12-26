# SAME-canonical incoming split for [9,9,1+4v+fv]

Status: actual Lean source and full imported-type audit saved; author checks pass, genuine review and native verification pending. This is a necessary predecessor cover. It does not assert an occurrence in orbit196 or exclude either arm.

For a canonical row d of orbit196 at positive k, W>=4 and bits f,v, suppose its first three column sums are [9,9,1+4v+fv]. Reflection at width4 equates the second and third values; the latter is at most6, so W>=5. The proof includes the explicit bound fv<=1 before linear arithmetic. The accepted canonical predecessor helper then yields the SAME a at k-1, L>=4, full admissibility, exact nextWidth=L's forward width W, and every output-column equality.

The nongrowing head forces input4 and the first incoming carry cut. The next cell is9+5b, with reflected carry1. The third cell is10+2v+(1-b)fv. The retained cuts are low[0,0,b,1] and high[0,1,1,z], with z+b+fv=1+2bfv and b,z bits. L=W.

The growing head forces input18. The next cell is9b and forces b<=c. The third cell is1+4v+fv+9c. The cuts are low[0,1,b,c] and high[1,b,c,r], with all three variables bits. L+1=W. No shared carry has been discarded or independently reselected.

Only the four displayed new scalar lemmas use new bit cases and omega. All ten helper bodies are literal copies of accepted ReturnedNine. The saved diagnostic examined1520 new bounded local transitions; its eight retained rows of cases obey both proposed formulae. This diagnostic omits central joins and canonical occurrence and is not a Lean acceptance receipt; it is saved without an old-census rerun.

## Existing sharpness boundary

The actual existing source lean/P196/EightCarryWidthBound/Sharpness.lean at60f4369e52919f52c5eaef95ff0f445cc0924417, blobaa0650063bfaea7356e199d67b430ce4b184b7c8, includes WidthThirteenWitness.rows true with [18,0,1,...]->[9,9,1,...]->[18,18,2,...] and corresponding canonical other-seed representations. Its two numerical seeds are9000001716109 and9000004163209. This was a source read, not a new native proof. It rules out treating this local pattern alone as an impossibility argument. Any actual196 exclusion needs additional orbit or first-palindrome information.

The current four-target native retry remains unchanged. This source is a future independent gate candidate only.
