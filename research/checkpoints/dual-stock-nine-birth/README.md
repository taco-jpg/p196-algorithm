# Two independently pumpable stocks synchronously become one nine reservoir

**Verified finite relay; not a Lychrel proof or infinite recurrence.**

Use the repository's unchanged folded carry transducer, with the ordinary paired-column encoding and doubled true center. Define

- L = [3,12,9,6,6,0,2,9,16,18],
- R = [0,2,9,16,18,12,12,9,6,15].

For every independent (m,n\ge0), the true even source

```
[16,18] · L^m · [3,12,9,6,15] · R^n · [0,2]
```

has the three exact original clocks **G,F,G** and ends at the true even row

```
[6,10] · 9^(10m+10n+6) · [8,12].
```

All four rows contain an ordinary coefficient greater than 9 and unequal to 11. This excludes both repository Bad branches at these four rows. The two source loops have independent multiplicity; equality (m=n) is not required.

The original `CompleteStep` proof in `AntiResetDualNine.lean` factors each clock into a prefix, first actual carry loop, middle, second actual carry loop, and true terminal suffix. Both loop port tuples are preserved including the G delay digit. The final odd-to-even epilogue is included in the computed output, not chosen independently.

Endpoints:
- `Fusion196.AntiResetDualNine.dual_nine` (propext).
- `Fusion196.AntiResetDualNine.target_shape` (propext, Quot.sound).

Strict Lean 4.19.0 warning-as-error compilation and independent official kernel replay passed. See `verification.json` and `dependencies.tsv`.

The endpoint is *not* the source shape: no indefinite replenishment, finite-seed Lychrel proof, or literal 196 theorem follows. The arithmetic witness at (m=n=0) is 993996902006003097, whose three true reverse-adds give 1784297502215702496, 8726372624273627367, and 16363636348536363645. Further clocks need a new verified relay.
