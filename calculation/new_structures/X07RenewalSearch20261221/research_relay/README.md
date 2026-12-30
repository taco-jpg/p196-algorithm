# Two-defect X07 relay attempt

This directory publishes the bounded research checkpoint. No decimal Lychrel
certificate or general exclusion theorem is claimed. Exact scopes are recorded
to prevent repeating the completed attempt.

## Existing work reused

The executed arithmetic dependencies came from the local
`taco-jpg/p196-algorithm` checkout at commit
`8973771e889a4de97d7e02fb1ef434a02c649ba4`; use that revision for exact reproduction,
or verify both dependency hashes against `results.json` before using another
revision. The live repository's X07 reports were separately audited at main
`9959500fc224934d808725feff52f5175b6bdf1d`. The program imports
`calculation/new_structures/bands/affine-corridors/two-counter-carry-engine/affine_rle.py` directly and reads
`calculation/new_structures/dynamics/repunit-quotients/complement-piston/renewal_events.json`. No upstream arithmetic
engine or repair data is copied into this checkpoint.

Pass the checkout with `--repo /path/to/p196-algorithm`, or set
`P196_REPO_ROOT=/path/to/p196-algorithm`.

## Exact source language

Digits are least significant first. From the existing 136 repair records, choose
the first representative of each signed mirror-difference word, giving 18
selected finite digit words. This is a selection of sources, not an assertion
that the resulting composite sources cover every combination of all 136
original repair words: gauge equivalence need not survive concatenation.

For two selected words D and E, gap digits u,v, and independent integers a,b,
form

    A(a,b) = D ++ u^[9(a+b)] ++ E ++ v^[9b] ++ [1],
    N(a,b) = A(a,b) ++ (9 - A(a,b)).

The second expression denotes the ordinary low-first decimal word. Its final
digit is 8, so it is canonical. Since both D and E have digit sum 8 modulo 9,
the sum of A is 8 modulo 9. Thus N is an X07 guarded source with zero central
nine-gap and two independent parameter directions. This is not obtained by
making the existing central reservoir longer.

The first sweep uses u,v in {0,9}; the second uses u,v in {3,6}. Each sweep has
18*18*2*2 = 1296 source descriptions. The quadrant is a,b >= 1000. The symbolic
search considers up to 80 actual reverse-and-add edges and stops if a pairword
has more than 400 affine runs or a comparison cannot be justified throughout
the quadrant. These are search bounds, not mathematical bounds on possible
certificates.

## Acceptance condition

The detector compares the entire symbolic pairword, including every finite
interface and every run length. It accepts only an exact return to an earlier
template with an integral translation of the counters, optionally exchanging
them. All intervening actual digit words must be nonpalindromic, as checked by
the imported exact symbolic normalizer and mirror zipper.

For a translation (a,b) -> (a+d,b+e), require d,e >= 0 and d+e > 0. For a swap
(a,b) -> (b+d,a+e), require integer d,e and d+e > 0. In the latter case choose
the initial domain

    a >= 1000 + max(0,-e),
    b >= 1000 + max(0,-d).

One loop remains in the proved quadrant. Two loops add d+e to both counters and
return to a subset of that initial domain. This handles a valid two-loop
resource exchange even if one individual displacement is negative.

Any candidate still requires independent ordinary-decimal replay, a review of
the exact interface equalities, parameter integrality, canonical realization,
all-phase nonpalindromicity, and the invariant domain before claiming a proof.

## Interpretation of the saved runs

`results.json` records exact configurations and completed versus incomplete
statuses. A log outcome named `no_cycle_within_template_bound` means only that
this detector found no accepted growing return in that source's inspected
template trajectory. It does not exclude other interfaces, periodic blocks,
other counter chambers, nonlinear or variable-time returns, or longer cycles.

The scans were launched before an explicit integrality restriction was added
to the detector. That older detector also allowed rational shifts. No candidate
was proposed during those scans, so tightening acceptance to integral shifts
cannot change their no-candidate outcome. The current source includes the
integrality restriction, the swap-domain formula, and configurable repository
location. This is not a claim that the edited source was rerun over the whole
search.

The detector requires two linearly independent parameter-coefficient rows.
A return that collapses to a rank-one language is outside its recognition scope.
Publication changes repository auto-discovery only; the recorded scans were not rerun.
