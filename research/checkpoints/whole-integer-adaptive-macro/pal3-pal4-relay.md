# Variable-stock Pal3 to Pal4 adaptive relay

For (v\ge3), let (E_3) be the palindrome whose half including its center is
`31020 (10)^v 2428`, and (E_4) analogously have half
`4056640 (68)^(v-2) 6062131`. The actual source numbers are **not** these palindromes:
they are `1 [11E+1 zero-padded to length(E)+2] 0`.

Set (k=v-3). The module encodes the original decimal numerals as five literal blocks, the two variable blocks being two-digit repeated words. Polynomial coefficient identities in (G_k=1+100+\cdots+100^{k-1}) prove:

* Five original clocks (FFFGG) take the source associated with (E_3) to a safe number of width (35+4k).
* This endpoint and the safe source associated with (E_4) have exactly the same original next iterate.
* Four original clocks (FFFG) from the latter reach the safe width-(36+4k) number `10408156576 (88)^k 97627411047177 (88)^k 96666428940`.
* At (v=4+4j), the first source is exactly the common endpoint from `AdaptiveABAlias.lean` at parameter (j+1).

All these paths and endpoint safety are proved with original `step`, `Palindrome`, and `SafeComponent.Connected`. True widths are proved via literal full block bounds. The original Lean 4.19 source blob `18aefc320c8e78cff7a5c22fc05778cfb9d7a4ac` passed strict independent elaboration and the official kernel checker; the four printed endpoints use only `propext` and `Quot.sound`.

**Scope:** This is a connected finite relay for every parameter, not a connected family across parameters. The selected nine-clock continuation of the A endpoint restores the bulk raw scalar 2 but does not restore the earlier literal head or center role. No unbounded safe component or Lychrel seed follows from this relay alone. The A endpoint's even-width hidden-pal shell uses (11E+10), not (11E+1); the corrected literal-pal selector has a separate prefix obstruction. No all-time conclusion is claimed.
