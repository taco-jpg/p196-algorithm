# Exact X07 original-family growth clock: source only

Status: SOURCE_ONLY_UNCOMPILED_UNREPLAYED. No native Lean compiler, replay,
or axiom-audit process was launched for this packet. Every candidate theorem
has a proof body; there are no placeholders or additional axioms.

For either original family, put h=originalWidth family m. The intended theorem is

    length(digits 10 (orbit 10 (originalSource family m) t))
      = 2*h + (t+1)/2,  for 0 <= t <= 4.

Thus the five ordinary decimal lengths are

    [2*h, 2*h+1, 2*h+1, 2*h+2, 2*h+2].

The four actual length increments are [1,0,1,0]. Here h=9+10*m for family A
和 h=13+22*m for family B. This is a finite four-addition clock, without an
assertion that the clock repeats later.

## Exact reuse

The parent Renewal module already supplies source length, source-to-template
binding, all ordinary phase transitions, 和 the original even/odd parameter
decomposition. No source or orbit identity is independently reproved here.

The existing MultiCounterJunction.norm_evalTmpl theorem computes normalization
for every counter vector from finite aligned carry data. Existing rows_good
provides those data for all sixteen original rows. The new consumer projects
the outgoing carry from that normalization equality. The four row carries are
(t+1)%2, namely [1,0,1,0], for row indices t=0,1,2,3.

LatticeBand.digits_of_norm already identifies the canonical ordinary digits.
Agent120.Neutral.norm_length preserves the coefficient-word length during
normalization. Agent120.Neutral.norm_getLast?_ge, together with the existing
nonzero row head, excludes deletion of a leading zero when the carry is zero.
The private canonical_length_from_carry lemma is only their length corollary;
it introduces no normalization algorithm or independent normalization proof.

The coefficient-word lengths in the four rows are
2*h+[0,1,1,2]. Combining those lengths with their carries gives the ordinary
lengths at original times1..4. Existing source_length supplies time0.

The Step.lean header mentions digits_evalTmpl, but that named public theorem
is absent from the current file. Its canonical-digit equality occurs inside
stepAligned_sound. This packet therefore uses the public norm_evalTmpl,
digits_of_norm, norm_length, 和 norm_getLast?_ge APIs directly.

## Candidate public endpoints

- X07FourStep.phase_normalization_carry
- X07FourStep.phase_digit_length
- X07FourStep.seed_orbit_digit_length
- X07FourStep.original_orbit_digit_length
- X07FourStep.original_growth_clock_1010

GrowthClock.lean imports only P196.X07FourStep.Renewal. Root owns the eventual
Lean gate 和 repository placement. Frozen verified endpoint sources remain
unchanged. The packet was saved in /tmp after workspace creation failed with
ENOSPC; its actual source must be copied into the remote research checkpoint.
