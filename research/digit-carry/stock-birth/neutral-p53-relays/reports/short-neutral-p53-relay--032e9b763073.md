# Short charge-neutral centered P53 relay

A genuine four-clock `GFFF` relay for **all** four independent parameters `u v a b : Nat`, with the original folded carry transducer, actual head and true center. The initial full word is the known P53 phase-0 exterior/18/0 prefix from `NeutralSingletonRelay` extended by a short neutral guard and genuine terminal opposite-nine stock:
```
C0_0 · 9^(u+16) · C0_1 · 18^(v+16) · C0_2 · 0^(a+16) · [7,18] · 9^(b+16)
center = 4 (odd)
```
The four-clock result is:
```
C4_0 · 9^(u+15) · C4_1 · 18^(v+15) · C4_2 · 0^(a+14) · [3,2,14,16,1] · 0^(b+15)
center = none (even)
```
Here the named finite caps are literal lists in the Lean source, not unverified placeholders. The terminal stock is opposite-polarity initially, is matched11 after the first F, and becomes a genuine centered zero stock after the second F. Its local collar has neutral mass: initial guard plus half-center = 7+18+2 = 27 ≡ 0 mod 9, final short collar sum = 36 ≡ 0 mod 9. All five rows have an ordinary coefficient greater than 9 and different from 11. No all-time recurrence, bounded-root cover, decimal Lychrel existence, or claim about literal 196 follows from this finite relay.

## Exact verification

`ShortNeutralP53Relay.lean` uses the existing `MultiwallCutMacro.Valid` and `step_of_valid` to retain four original physical loop cuts, then proves every step, shape and high witness for arbitrary natural stock edits. The independently reproduced Lean 4.19.0 warnings-as-errors compilation and official Lean4checker v4.19.0 kernel replay passed all 14 reported endpoints, with only `propext` and `Quot.sound`. No sorry, admit or native_decide.

The source and generator Git blobs are preserved unmodified. The generator reconstructs the original actual decimal base path and cut labels from the exact `NeutralSingletonRelay.lean` input, not from a surrogate transition model. See `manifest.json` for exact import identities and the existing [dependency/replay manifest](../multiwall-variable-recharge/manifest.json).

To regenerate:
```sh
python generate.py ../centered-stock-relay/NeutralSingletonRelay.lean ShortNeutralP53Relay.lean
```
Compile the existing dependency closure with Lean 4.19.0, then compile and run official lean4checker on `ShortNeutralP53Relay`. Verify the source hash before replay.

The remaining mathematical task is a true regenerative continuation returning with nondecreasing reservoirs, or another actual existence argument.
