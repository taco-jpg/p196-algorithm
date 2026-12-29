# Original decimal reverse-add: mod 11 and independent RLE pumping

**Scope:** exact integer arithmetic and finite-step necessary palindrome guards. No assertion of actual infinite trajectory, realizability of arbitrary pumped folded coefficients, or Lean kernel verification. Coordinate with #610/#625/#213; distinct from mod-3 charge and direct digit equality.

Let `n = Σ_{i=0}^{L-1} d_i 10^i` be a positive integer of canonical width `L`, `d_{L-1} != 0`, and `rev_L(n)=Σ_i d_i 10^{L-1-i}`. This numeric reverse definition permits trailing zeros. Since 10 = -1 (mod 11),

`rev_L(n) = (-1)^{L-1} n (mod 11)`.

Thus `T(n)=n+rev_L(n)` satisfies
- source even width: `T(n)=0 (mod 11)`;
- source odd width: `T(n)=2n (mod 11)`.

For every actual trajectory with canonical widths `L_t` and residues `r_t=n_t mod 11`, `r_{t+1}=0` when `L_t` is even, and `r_{t+1}=2r_t mod 11` when `L_t` is odd. After the first even-width source, all subsequent residues are zero; before then `r_t=2^t r_0 mod 11`.

Put `a_i=d_i+d_{L-1-i}` (center `2d_i` when odd), so the *uncarried folded coefficients* represent `T(n)=Σ_i a_i 10^i`, including a possible top carry and coefficients up to 18. Exact residue:
`rho(a)=Σ_i (-1)^i a_i (mod 11)`.
Symmetric pairs cancel for even L and reinforce for odd L.

For least-to-most-significant RLE coefficient runs `a=c_1^{ell_1} ... c_K^{ell_K}`, define `s_j=Σ_{h<j}ell_h`. Then
`rho(a)=Σ_j c_j (-1)^{s_j} (ell_j mod 2) (mod 11)`.
Independent exponent increments alter rho only through their individual parity bits. If *each* increment is even, rho is identical. A merely even **total** width change does not ensure invariant rho: e.g. coefficient runs `1^1 2^1` have rho=-1, while `1^2 2^2` have rho=0, both total widths even and changed by 2. Fixed end caps obey the same rule provided their positions shift by even amounts.

Canonical width of T(n) is L or L+1, never smaller, because n >= 10^(L-1) and T(n)<2*10^L. The upper carry/overflow decides which.

Every even-width decimal palindrome is divisible by 11 (alternating pairs cancel); odd-width palindromes need not be. At target time t>=1 with even L_t, a necessary (not sufficient) guard is r_t=0. If source L_{t-1} is even this is automatic. If source L_{t-1} is odd, it is equivalent to r_{t-1}=0, since 2 is invertible modulo 11. After any earlier even-width source this is automatic as well.

For a fixed finite symbolic branch with actual canonical widths and fixed labels, each exponent parity vector determines the residue through the RLE formula; the even-target palindrome obstruction is the finite test `L_t even AND r_t != 0`. This remains conditional on the branch actually corresponding to original arithmetic (correct carries, terminal overflow, width, center and source-digit split). Mod-11 divisibility is never sufficient for a palindrome.

Concrete original arithmetic: n=109 (odd width), rev=901, T(n)=1010 (even width). Since 1010 mod 11=9, this target cannot be an even palindrome. Next T(1010)=1010+101=1111, an even-width palindrome with residue zero. Thus a genuine first-step obstruction does not propagate past an even-width source.

Parametric check: n_m=10^(m+1)+9, m>=1, with decimal word 1 0^m 9. Its reverse is 9 0^m 1, and T(n_m)=10^(m+2)+10, whose width is m+3. For odd m this target width is even and its residue is (-1)^(m+2)-1=-2 mod 11, ruling out palindrome. For even m the target width is odd and its residue is zero, imposing no even-palindrome guard. Pumping m by even increments preserves the distinction.

**Verification status:** mathematical derivation only, no Lean4.19.0 compilation or kernel replay in this publication. No sorry/admit/native_decide claimed or used. No all-N DFA exclusion, infinite nonpalindromic trajectory, or physical pump realization inferred.
