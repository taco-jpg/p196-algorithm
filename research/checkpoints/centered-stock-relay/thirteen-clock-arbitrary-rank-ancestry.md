# Arbitrary-rank authentic thirteen-clock production

`ThirteenClockRepeatedBlockBirth.lean` (exact blob e636b50b1476a66a336323f59c56397b0ae67ee1) imports the public `ThirteenClockEightStockBirth` (exact 9cca2efbb94612e9b05d5249522a943a6d75a254). The full genuine chronological cut state at column 110 equals that at column 340 for every one of the thirteen source clocks (axiom-free `full_join`). Therefore the entire four-stock middle block between those cuts can be repeated any finite number of times, independently pumping every stock, without changing the true head or terminal.

The source word is represented exactly by `row 0 a xs b c d`, where xs is an arbitrary list of Quad parameters. The genuine target `row 13 a xs b c d` has true center 0 and:
- prefix A · 9^(4+a) · W;
- for each x in xs, 18^(7+x.a) · R · 9^(2+x.b) · C · 0^(7+x.c) · A · 9^(2+x.d) · W;
- suffix 18^(7+b) · R · 9^(2+c) · C · 0^(4+d).

For every finite list xs and all nonnegative stock parameters, all thirteen original CompleteStep transitions hold; `width_delta` gives genuine width growth 4. `earlier_birth` gives a positive actual source n for ANY actual target m realizing the target word, with orbit n 14 = orbit m 1 and FirstHit m j implies FirstHit n (j+13). Independent rank is unbounded; the earlier eight-stock theorem is the one-middle-block case.

Native and root independently replayed Lean 4.19.0 strict warning-as-error and official kernel (exit 0), all eight endpoints, only standard axioms. Scope: genuine arbitrary-rank finite ancestry, not an infinite safe orbit. The source cap class is different and no recursively closed finite-root selector, lower-rank regenerative contact, or decimal Lychrel existence theorem is claimed.
