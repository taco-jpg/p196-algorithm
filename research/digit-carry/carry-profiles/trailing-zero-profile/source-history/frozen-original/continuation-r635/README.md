# Decimal ZeroPast continuation — researcher 635

**Status: checked partial research. P196 remains unresolved.**

This packet extends the original trailing-zero handoff at
`d433017a9e2e6cd673b341dec85d2f1ceb17b9d7`, using the original natural-number
decimal reversal, reverse-add, canonical digits, and physical carry definitions.
It contains a time-uniform necessary constraint on the actual 196 orbit and an
arbitrary-width constructive counterexample to the sufficiency of the existing
`Protected` invariant. It does not establish an invariant sufficient to prove
all-time nonpalindromicity of the actual 196 orbit.

The earlier immutable recovery publications are
`ef431e75660c0e578fb378552d3b1c518854312d` and
`f7b313b3f718c6dadf3d5a51d6ad286175ac9d0f`.
`RECOVERY.md` and `RESULTS.md` describe those earlier snapshots. This README
and `verification.json` give the status of the completed continuation.

## 1. Verified original ZeroPast draft

Write `N(t) = Lychrel196.orbit 196 t`, and let `ExactZeros N(t) k` mean
`10^k` divides `N(t)` but `10^(k+1)` does not. The original draft
`ZeroPast.lean.in` is preserved byte-for-byte. Its source SHA256 is
`580a683571b8502ee422d3b4b81d4350be3fe84a214104ae775b2516093072c5`.
Verification of this existing proof is not claimed as new authorship.

For an exact-three-zero event at time `t`, the theorem retains an actual
physical predecessor witness. If its reflected carry
`carry (columnSum d L) (L-1)` is one, then `PastThree t` holds:

- `t >= 9`;
- `N(t-4)` has exactly one trailing zero;
- `N(t-1)`, `N(t-2)`, and `N(t-3)` have nonzero units digits;
- `N(t-j)` is nonpalindromic for every `0 <= j <= 5`.

If `N(t+1)` is a palindrome after exactly three zeros at `t`, the same
history is necessary. These statements follow from the prior checked
five-row history and its exact decoder. The decoder's finite proof table
is split into fourteen modules to control resource usage; its outer
quantifiers and cases are preserved.

## 2. New actual-orbit renewal constraint

Suppose `t` is a high-reflected-carry exact-three-zero event. If `s<t` is
any earlier event with exactly `k>=2` trailing zeros, and `b_s` is the
reflected carry of that same physical predecessor, then

```text
s + 13 + 5*b_s <= t.
```

In particular, every such earlier event is at least thirteen steps earlier;
if its reflected carry is one, it is at least eighteen steps earlier.
The theorem has no upper bound on `s`, `t`, either physical width, or the
older zero count `k`. The current zero count remains exactly three.

The proof uses the exact single-zero event at `t-4`. An older multiple-zero
event cannot be one of `t-4,t-3,t-2,t-1`. Applying the existing physical
zero-window theorem to `s` and `t-4` gives a gap of `9+5*b_s`; adding the
four retained history steps gives `13+5*b_s`.

The package also retains the forward consequence: every later zero-units
event `t+j`, with `j>0`, has `j>=14`. This is a zero-event separation
statement. It is not a fourteen-step palindrome exclusion.

Principal new endpoints:

- `DecimalZeroProfile.past_three_older_profile`;
- `DecimalZeroProfile.past_three_older_high`;
- `DecimalZeroProfile.actual196_three_strong_renewal`;
- `DecimalZeroProfile.actual196_three_renewal`.

The weaker thirteen-step version was already published in the first checked
continuation `f7b313b3...`. `ZeroRenewalStrong` retains the literal older
physical carry instead of replacing it by a lower bound.

## 3. Constructive arbitrary-width family

Let `R_a(m)` denote a string of `m` copies of decimal digit `a`; juxtaposition
below is decimal concatenation, not multiplication. For every natural `n`,
the following are exact successive original reverse-add iterates:

| Time | Decimal digits | Width |
| --- | --- | --- |
| 0 | `9993 R_8(n+4) 0051` | `n+12` |
| 1 | `11494 R_7(n+3) 64050` | `n+13` |
| 2 | `16541 R_5(n+3) 13461` | `n+13` |
| 3 | `32973 R_1(n+2) 028022` | `n+13` |
| 4 | `550551 R_2(n+1) 165945` | `n+13` |
| 5 | `1100112 R_4(n) 4321000` | `n+14` |
| 6 | `1101346 R_8(n) 6431011` | `n+14` |

All seven rows are canonical. The fifth iterate has exactly three trailing
zeros, its predecessor has the actual reflected carry one, and the sixth
iterate is a palindrome. No first-palindrome claim is needed here.

The first five four-column profiles are, respectively,
`(10,14,9,3)`, `(1,6,4,13)`, `(2,12,9,7)`, `(5,4,9,15)`, and `(10,9,9,10)`.
The seed satisfies the existing `Fixed` condition with its actual reflected
cut-four carry. The accepted original `protected_step` theorem then gives

```text
forall n t, Protected (orbit (ZeroFamily.row n 0) t).
```

Consequently the following proposed sufficiency statement is false:

```text
forall x, Protected x -> forall t, not (Palindrome (orbit x t)).
```

This is proved constructively at arbitrarily large widths. The width `n`
is symbolic throughout the digit, carry, emission, canonicality, and
palindrome proofs. No bounded search is being promoted to a universal result.
The carry formulas are proved by induction on the actual carry index;
`protected_all` is a separate induction on all future times.

Principal endpoints in `DecimalZeroProfile.ZeroFamily`:

- `step_row` and `orbit_row`;
- `family_hit` and `high_three_physical`;
- `profile_rows`, `protected_seed`, and `protected_all`;
- `arbitrarily_wide_protected_hit`;
- `protected_does_not_imply_safety`.

This family is not asserted to lie on the orbit of 196. It establishes a
limitation of `Protected`, not a counterexample to P196. The stronger
actual-seed history and its reachability constraints are not discharged
by this construction.

## 4. Remaining mathematical gap

The necessary history and separation constraints do not yield a
contradiction for a putative actual-196 palindrome. A sufficient invariant
must use additional information about actual-seed reachability or deeper
carry/history constraints, and must handle the relevant trailing-zero
lengths. Neither a closed sufficient guard nor a proof that the surviving
dangerous histories cannot occur has been obtained here.

An exploratory projected-predecessor calculation also found predecessors
for both fourth-column values 3 and 4 in the oldest decoded profile. That
calculation is not a physical lift and is not an accepted theorem in this
packet. No proposed exclusion of that profile is claimed.

## 5. Verification and provenance

The final native pass used Lean **4.19.0**, commit `6caaee842e94`.
All 36 modules in `module_order.json` passed:

1. strict compilation with `-j1 -DElab.async=false -DwarningAsError=true`;
2. official `lean4checker -v MODULE` replay of the same generated object;
3. a strict imported audit printing every public theorem's type and axioms.

The audits contain 66 public endpoints: 43 in the new renewal/family modules,
and 23 in the recovered decoder/ZeroPast modules. Helper and bridge endpoints
are counted in those totals; they are not 66 separate advances on P196.
Every printed axiom set is empty or a subset of
`propext`, `Classical.choice`, and `Quot.sound`. The selected source scan has
no `sorry`, `admit`, `native_decide`, or new axiom declaration.

Successful final compile receipts are attempts 201 and 203; same-object
replay and audit receipts are attempts 203 and 210. Attempt 202 preserves
the failed `Guard` decidability setup and its exact failed source. Attempt
200 has an incomplete checker receipt after a session disruption; it is
not credited. Older durable successful receipts remain historical evidence.
The two host replacements and lost intermediate receipts are documented in
`RECOVERY.md` and `recovery/SECOND_RESET.md`; lost logs are not reconstructed
or credited as final acceptance.

Fifteen original provider objects were recovered byte-exactly from the
pinned handoff, along with their original sources. They are listed in
`reused/restored_original_objects.json`. The foundation was reused with
source SHA256 `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`
and object SHA256 `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4`.
These cached providers are distinguished from freshly compiled modules in
`verification.json`. The final closure uses the original monolithic
`ZeroTrace`, not the earlier resource-motivated split draft.

`verification.json` binds every accepted source, object, command, log,
public endpoint, and printed axiom set. `receipts.jsonl` contains the exact
commands, working directories, `LEAN_PATH`, exit codes, and durations.
`objects.jsonl` records source/object hashes after successful compilation.
Historical split-source and failed drafts remain inactive and do not
inherit the final acceptance status.

This is an isolated checkpoint. It is not independent agent review,
active-module registration, a whole-repository CI run, a readiness change,
or a main merge. No new branch or delegated task was created.

## 6. Reproduction

The GitHub source snapshots have the suffix `.lean.in`; the Library recovery
archive contains the same source bytes under `.lean`, plus objects and logs.
`reproduce.py` materializes either form into a new directory, verifies the
source and reused-provider hashes, then runs the complete selected module
order with strict compile, same-object replay, and audit.

Supply an installed Lean 4.19.0 runtime, the matching official checker,
the exact foundation source/object, and the fifteen pinned provider objects.
The original providers can be obtained from the handoff's `objects/` tree;
the recovery archive already contains them in `obj/`. Plain `.olean` and
gzip-compressed `.olean.gz` provider files are supported.

```bash
python3 reproduce.py \
  --work /tmp/p196-zero-past-replay \
  --lean-bin /path/to/lean-4.19.0-linux/bin \
  --checker /path/to/lean4checker \
  --providers /path/to/recovery/obj \
  --foundation-source /path/to/recovery/src/P196/Foundations/LychrelDigitSums.lean \
  --foundation-object /path/to/recovery/obj/P196/Foundations/LychrelDigitSums.olean
```

The wrapper is convenience tooling; the final acceptance evidence is the
recorded native commands and logs, not an unobserved invocation of this
wrapper. Its Python syntax and preparation path are checked separately.
The nonempty destination check prevents overwriting a prior evidence run.

