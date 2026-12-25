# Q1127 nine-run residue

Status: complete source-only checkpoint, UNCOMPILED. No branch reference or native job is created by this checkpoint.

## Exact public statement

For every natural k and supplied canonical representation n,d of width 2*k+9, assume the SAME paired columns begin [11,2,7], all positions 3 through k+3 are nine, and position k+4 is ten. Then:

    n % 11 = if k % 2 = 0 then 1 else 0

The imported audit expands every hypothesis. There is one public endpoint:
P196.Direct196Nongrowth.Q1127NineRunResidue.canonical_mod_eleven.

## Proof structure

Canonical paired columns are symmetric. Three uses of the accepted decimal value-shift identity peel the outer coefficients11,2,7 and their reflected counterparts. The remaining word has k+1 nines on either side of a central ten.

For an equal outer coefficient a on odd total width, the residue changes by r ↦ 2*a+10*r modulo11. The central-ten/nine-shell value is ten for an even number of shells and eight for an odd number. Restoring the three fixed outer shells therefore gives the full paired-word value modulo11 as two when k is even and zero when k is odd.

Accepted FoldedDecimal.step_eq_word_value identifies that value with the actual step of this SAME n. Accepted AstraModular.step_mod_of_dvd99, specialized to11 and the exact odd width, identifies it with 2*n modulo11. Since n%11 lies in0..10, cancellation gives the asserted residue.

## Dependency and scope

The sole import is the accepted Foundation source at8201686890cd73cb7cef9269da49f2297d064446, SHA256 ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57. Existing value, reflection, power-residue and actual-step APIs are reused.

The theorem applies to every canonical realization of the stated paired word. It does not import Q1127NineRunCompletion, assume that source has compiled, or require a particular carry history. Its odd-k consequence can be applied to the uniform completion theorem when that theorem receives genuine acceptance.

No inverse query, orbit search, or repetition of the581-candidate computation was performed. The uniform completion's original failed attempt remains a failed attempt; this separate residue proof makes no claim of196 reachability. Independent source review and strict native verification are still required.
