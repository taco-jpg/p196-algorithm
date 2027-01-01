# Staggered a13 → a7 entry

This exact finite relay starts from an odd folded source with ordinary raw word

`[13,1,5,9,11,15,9,12,9,6,8,8,4] ++ 9^s ++ [14,10,10,12,9,6,9,3,7,9,13,16]`, doubled center 12, for every integer s ≥ 4.

Its true original reverse-add clock is `GFFGFGFG`. After eight clocks the exact folded word is `[7,13,5] ++ 9^(s+22) ++ [13,5]`, doubled center 4. Every row of the relay is nonpalindromic. The source/target decimal widths are 2s+51 and 2s+55. The base packet and complete physical port loop at the insertion cut (ordinary cut 14) certify arbitrary additional singleton9 columns, rather than merely sampled traces. The root independently replayed seven stock sizes s=4,5,6,7,10,21,100, all 56 original BigInt transitions, the exact folded target, every safety row and the full insertion-port loop. Exact base packet blob: `876dbfe9cbee14ef92c79473ce9433d9fd8684d6`.

**Scope:** finite, all-parameter safe ancestry, not a recurrence or a proof of a Lychrel number. The 9-stock is opposite at the relevant growth clock; replacing it by a matched extreme is not a valid same-growth alias. No return of the target family to this source class has been established.
