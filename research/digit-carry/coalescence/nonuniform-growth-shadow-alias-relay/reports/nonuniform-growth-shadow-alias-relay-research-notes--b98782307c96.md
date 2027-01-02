# Nonuniform growth-shadow alias relay

This checkpoint is an exact finite family of actual decimal reverse-and-add coalescences. It does **not** establish an infinite trajectory or a Lychrel number. A raw row is the ordinary digit-pair sum word, followed where applicable by twice the true center digit. `G` means genuine decimal width increase, `F` no increase.

Define nine-column tiles
```
A = 1 3 7 7 3 1 9 5 9
B = 1 3 3 1 9 5 9 5 9
```
For an arbitrary finite word of k tiles, the actual source has prefix `13 5 9 5 9`, then the tiles, true odd center sum 0. The actual calendar is GFGG. Both tiles return the identical full four-clock physical port stack `[9,3,20,2]` and their final output is `4^9`. The genuine terminal computation appends `[3,1]` with no center, so the final raw row is
```
1 0 9 10 2 · 4^(9k) · 3 1
```
All original numerals at ages 0 through 5 are nonpalindromic; age 5 is identical for every choice of tiles at fixed k. **Age 6 is a palindrome**: the following F output raw row at age 5 is all-low (prefix `[2,1,9,0,5]`, bulk `8^(9k)`, suffix `[6,2]`). Thus this short-head family cannot be a Lychrel source. The source prefix also has no four-clock ancestry: exact inverse F/G head prefixes are uniquely `[6,12,14,2,4]`, then `[3,6,7,1,2]`, then `[1,13,3,0,11]`, then empty, independent of any subsequent body or true center.

## A genuinely deeper variant with another head and terminal
```
C = 1 9 13 9 1 9 0 2 2
D = 8 3 0 3 8 2 2 0 9
```
The true source raw row is `[15,6,5,7,2,2,0,9](CD)^k` with odd center sum 2. The calendar is GFGFGG. The pair CD returns full six-clock cut stack `[9,1,9,3,20,2]` via intermediate `[2,1,9,3,20,2]`. At age 2 its raw row is `[13,5,4,5,9,9,5,9]A^(2k)[3]`, even. Every A there can be replaced with B independently, and all choices have the identical actual common future at age 7 of the original source (five clocks later). The final age-6 raw row is `[1,0,9,9,9,18,9,3]4^(18k)[8,7]`, true center sum 2. All original numerals at ages 0 through 7 are nonpalindromic, and all alternative age-2 choices have safe intermediate clocks to the same common future. The specific source head prefix has no third-clock ancestry (again independent of the body). The separated scalar stock of the final family depletes rather than demonstrably renews; no all-time recurrence is proved.

The all-parameter result follows from exact ordinary Walk concatenation with matching full carry/delay ports and exact true terminal epilogues, not finite extrapolation. Root independently replayed the two exact standalone Node providers: first 255/255 literal all-bit cases k≤7, second 1365/1365 alternate bit tapes k≤5. The code has no unproved approximation to the physical transition. These are mathematical finite identities plus executable exact checks, **not** Lean/kernel theorem claims.

```
node relay.js
node deeper.js
```

Immutable provider blobs: relay.js `9b0669aa82ba1c0d61bb76af6dcbd83f4a2339c5`, deeper.js `f8f5336e7ed127d6d7441a3dc822747e49579a75`.
