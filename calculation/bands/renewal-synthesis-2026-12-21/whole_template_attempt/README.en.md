> **English reading copy.** This is a translated presentation of [the preserved source](README.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Complete uniform-band cycle synthesis

**UNDECIDED for base 10. No decimal witness or Lean proof.**

Baseline repository: `9959500fc224934d808725feff52f5175b6bdf1d`.

The target is an exact complete pairword cycle

`P_t(L) = B_t ++ [s_t]^L ++ reverse(B_t)`

with `P_t(L) -> P_(t+1)(L+g_t)`, cyclic finite exterior rows `B_t`,
nonpalindromic actual successors, and positive total length gain.
For the decimal target, `s_t` follows `[8,16,14,10,2,4]`, the period is 72,
and the growth clock is `(10)^36`. The prescribed root-17/prefix-11 option
uses the first 11 columns of the repository's rec2 p8 exterior. This selects
a narrower constructive family.

## Exact arithmetic and scope

Every exterior cell retains both physical carries, the normalized lower and
upper digits, the leading-one overflow partner, and the one-column mirror
lag. A nonneutral scalar band fixes both its carries to `c = [s >= base]`;
its normalized digit is `a = (s+c) mod base`. The overflow seam condition
sets the last exterior upper digit to `a`. Consequently the finite equations
imply the complete pairword transition for every positive band length.

The actual digit-mismatch guard protects every successor. A successful
certificate should use the normalized first sum as its starting seed,
or independently check a chosen initial digit splitting. No successful
decimal instance was obtained.

Earlier runs required an odd coefficient in every phase. The current model
uses the weaker exact normalized-digit mismatch. `--odd-guard` reproduces
the earlier restriction. The finite case with root 18/width 12 was UNSAT
under the stronger guard. Widths 24, 32, 48, 64 otherwise reached time
limits. These outcomes exclude no broader format.

The optional CaDiCaL CNF-translation attempt was interrupted before its
translation finished. No SAT-backend result from that attempt is claimed.

## Reproduce the main exact-guard target

```sh
python3 uniform_exterior_sat.py --period 72 --width 48 --prefix 11 --root 17 --timeout 55 --out p72_w48_exact_guard.json
```

For earlier constrained runs, add `--odd-guard`:

```sh
python3 uniform_exterior_sat.py --period 72 --width 24 --timeout 30 --odd-guard --out p72_w24.json
python3 uniform_exterior_sat.py --period 72 --width 32 --prefix 11 --root 17 --timeout 55 --odd-guard --out p72_w32_root17.json
python3 uniform_exterior_sat.py --period 72 --width 64 --prefix 11 --root 17 --timeout 55 --odd-guard --out p72_w64_root17.json
python3 uniform_exterior_sat.py --period 72 --width 12 --root 18 --timeout 55 --odd-guard --out p72_w12_root18.json
```

`P196_REPO` can name the baseline checkout; otherwise the published script
locates the enclosing repository.

## Positive control and independent review

The same Z3 encoding found a base-4 cycle at period 6, width 13,
clock `011001`, scalar 4. This is only a control:

```sh
python3 uniform_exterior_sat.py --period 6 --width 13 --base 4 --clock 011001 --scalar 4 --timeout 10 --out ../certificate_attempt/uniform_b4_control.json
python3 ../certificate_attempt/validate_controls.py
```

The stored control passed independent ordinary base-4 arithmetic through
two complete cycles at each of four band lengths. This validates the
encoding's ability to recognize a complete cycle; it supplies no decimal
existence result. The earlier failed base-4 probes are retained only as
historical attempt receipts.
