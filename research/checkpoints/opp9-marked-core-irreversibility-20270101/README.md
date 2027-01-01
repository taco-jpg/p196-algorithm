# Irreversible homogeneous pumping cores and exact two-family failure

2027-01-01 Pacific. Original decimal reverse-and-add. Paper theorem plus executed Python arithmetic; not Lean checked, not an existence proof. Read main stack-head-budget README/recovery.py, asymmetric CBB and two-cell GF8 rewrite checkpoints. Pivot away from monotone prefix rewriting and generic cap enumeration.

## Mark transport theorem
At a cut j in the ordinary folded word let l be ascending carry, h outgoing descending carry, and d the preceding high emitted digit (on G). A single-symbol closed port loop at coefficient r means the ascending and descending bits are unchanged across that column; on G the high digit is also unchanged across it. Thus
    floor((r+l)/10)=l, floor((r+h)/10)=h,
    a=r+l-10l=r-9l, b=r+h-10h=r-9h.
The loop emits y=a+b=2r-9(l+h) on either clock, since the delayed high digit equals b on G. Inserting k extra copies of the loop preserves both boundary bits and the delayed digit; it inserts exactly k copies of y in the output at the corresponding cut. The true head, clock, parity and actual center update are unchanged. This follows directly from the two directional carry recurrences, including the final center update; no prescribed artificial clock is needed.

If r<9 then l=h=0 and y=2r; if r>9 then l=h=1 and y=2r-18. In particular y is even, never 9. For r=9 the only possibilities are y=18,9,0 for l+h=0,1,2. Any uniform closed loop on nonnine material stays nonnine at every future transport, and 0 and18 are individually absorbing. A diagonal phase of a nine loop permanently extinguishes its ability to be an opposite-nine witness. A nonconstant periodic port loop which becomes homogeneous cannot become nonconstant again: for constant input the cyclic carry maps are either resetting (r!=9) or identities (r=9), hence each directional carry is constant around the closed cycle, and so is the emitted coefficient. This argument applies to individual transported blocks, not merely stationary caps.

Consequently any proposed infinite renewal with finitely many marked homogeneous pumping cores, using an opposite-nine marked core as the nonpalindrome witness at each clock, must contain at least one core that stays opposite-nine forever (provided all marks are genuinely transported as homogeneous closed loops). The active sets of such marks are nested and nonempty; finite intersection suffices. Permuting marks or merging stock cannot restore a lost mark's ability. This rules out a finite collection of homogeneous cores that cycle through diagonal phases and recharge each other. It does not rule out fresh unmarked contact-generated witnesses or nonconstant periodic blocks that never become homogeneous.

## Exact marked loss in two known recovery families

Rather than new cap enumeration, follow the original FFFF-GF-GF and CBB witnesses along their true autonomous orbits. Fix exterior/terminal stock lengths at 24; vary M, the middle nine length. For FFFF choose M=128 as the reference, and for CBB choose M=24. At each clock locate the maximal homogeneous run containing the transported marked cut and move the cut to its interior midpoint. Moving the cut anywhere inside the same homogeneous run represents exactly the same extended word. At the midpoint the arithmetic audit checks both carry self-loops and the delayed high digit on G. Since every inserted copy preserves the full ports, induction extends the entire reference trace to arbitrary M >= reference; the maximal marked run gains exactly M-reference copies and the same head and true center occur.

The exact first diagonal losses are:
    FFFF: source clock 148, marked length M-49, l=h=0, output core 18.
    CBB: source clock 28, marked length M-5, l=h=0, output core 18.
All earlier marked source clocks have opposite bits and a run of at least three. Thus arbitrarily increasing the middle stock cannot postpone these particular orientation failures at fixed flank lengths. This is an arbitrary-M finite-time theorem, not a claim that the seed reaches a palindrome or that all possible flank lengths fail. In particular the original FFFF recovery family with these flanks cannot be rescued just by extending its original nine gap. A new nonconstant block or a fresh contact-generated witness is required.

Executed audit.py using Python 3: 8 actual concrete finite seeds, 712 direct original integer transitions, 1424 exact insertion comparisons; all source rows checked nonpalindromic, full folded word and true center checked including final row. Reference port loops establish the arbitrary-length result independently of the finite sample comparisons. No Lean executable available, no changes to original definitions, no sorry/admit/native_decide, no Work or Codex.

Remaining gate: a physically recurrent nonconstant stock loop with no homogeneous phase, or genuinely new unmarked witness regeneration. No all-time positive finite seed established.
