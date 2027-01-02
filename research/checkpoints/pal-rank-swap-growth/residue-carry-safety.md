# Original numeric nonzero-residue carry guard

For M=3 or9, suppose a positive integer n is nonzero modulo M. Let C
be its total real decimal carry count on the original reverse-add step,
including the final carry. Assume C>0; when the step actually grows
one digit, additionally assume C is divisible by M.

Then the original next integer is not a palindrome. Indeed a flat
palindromic result requires every raw column sum low and hence C=0.
A growth palindrome requires raw column sums 0 or11 and its actual
column carries satisfy q_i=11 c_(i+1). Summing gives
2 digitSum(n)=11 C. If C is 0 modulo M, the invertibility of 2 modulo
M implies digitSum(n)=0 modulo M, hence n=0 modulo M, contrary to the
assumption. This is the exact original numeric criterion, not a
modified digit algorithm.

Since reverse-add doubles residues modulo9, nonzero classes modulo3
or9 remain nonzero. Therefore an actual infinite orbit satisfying the
stated carry guard at every step would give a Lychrel witness at its
first output. Such an orbit has **not** been constructed. The M=3
version handles unit residues modulo9; the M=9 version also handles
the nonzero multiples3.

The Lean module ResidueCarrySafety.lean uses original DecimalMass
carryCount and original actual F/G palindrome criteria, proves
digitSum_residue9, guarded_step_not_pal, nonzero_residue_step,
nonzero_residue_orbit and the conditional guarded_orbit_implies_lychrel.
Exact blob a3e0bbe83923fd896965f36cfedf18d7998de4fa passed strict Lean
4.19 and official lean4checker, all five endpoints standard logical
axioms only; no sorry/admit/native_decide. The missing obligation is
a finite actual seed and its unbounded-time guard, not the arithmetic
soundness theorem.
