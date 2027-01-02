# Universal center-extension cover obstruction, width +4

**Scope.** This negative result concerns a universal lifting scheme: preserve a given actual base reverse-add orbit as the exact ordinary folded prefix, adding two ordinary pairs (four true decimal digits) at its center, and require every augmented numeral to remain nonpalindromic. It allows the initial collar to depend on the entire future base trajectory. It does not exclude a base-specific lift at another seed, other width offsets, moving/redefined base trajectories, or decimal Lychrel existence. No Lean theorem is claimed.

For an ordinary raw folded list q_0,...,q_(m-1) and true odd center c, the next original numeric value is uniquely determined by the symmetric decimal column sums (regardless of the original paired digit split). For the base seed 10 the initial raw word is [1], even width. Every positive width-six augmentation with this prefix has raw word [1,a,b], a,b in 0,...,18. All 361 classes have admissible literal representatives, and q_0=1 ensures the initial number cannot be a palindrome.

The exact original BigInt verifier enumerates these 361 classes and propagates their literal next numerals, retaining only nonpalindromic actual rows with true width equal to base width +4 and exact base ordinary folded prefix. It does **not** require the complete physical carry terminal gate, which is a relaxation of the intended lift. A negative under this relaxation is sufficient.

The actual base path is

```
10 -> 11 -> 22 -> 44 -> 88 -> 176 -> 847 -> 1595.
```

Surviving initial classes after the successive seven true clocks are

```
81, 16, 4, 1, 1, 1, 0.
```

The sole class after clock four is [a,b]=[0,18], represented by 109900. At clock seven the actual augmentation is 15704975 with ordinary raw word [6,12,16,4], whereas base 1595 has raw word [6,14]. Thus even this relaxed simulation fails. A universal noncausal initial-collar cover of width +4 would have to include this particular actual stream and is impossible.

The exact verifier is `check.js`, blob 72cb14e32690d3318157252df1a509a589f46fbd, independently replayed against its immutable blob.

## Analytic obstruction to bounded-local universal initialization (arbitrary collar width)

For every r>=0, take two admissible even source raw words with heads 4 and 5 followed by the identical suffix

```
14,14,(4,4,14,14)^r,4.
```

Each is a true no-growth step: the suffix begins with the original physical port low0/high1 and ends at true terminal low0/high0. Each suffix output raw coefficient is 9. The heads emit 9 and 11 respectively, so the successor terminal carries are opposing cases (low/high both0 versus both1: all the suffix nines transmit the incoming carry). The original inputs agree on arbitrarily many terminal-side raw cells and full ports.

Any deterministic bounded-local initialization of an even collar of width 2k assigns the same padded inner integer W to both sources for sufficiently large r. Its first no-growth update is identical because both input terminal low carries are zero. To simulate both successor true terminal gates, the common updated collar W' must have floor((W'+rev(W')+l)/10^(2k))=l for both l=0 and l=1. Hence W'+rev(W')=10^(2k)-1. Every mirrored raw pair of that collar is then exactly 9 (the decimal units column is 9 with no incoming carry, inductively). The head-4 base successor is itself all-nine raw, so its augmentation's entire raw word is all-nine, making the next original number a palindrome. This rules out bounded-local initialization that must work for all actual bases, regardless of fixed collar width. It does not rule out a globally predictive initialization, which is why the separate exhaustive width +4 counterexample above is useful.

No larger-width enumeration or general base-specific exclusion is asserted.