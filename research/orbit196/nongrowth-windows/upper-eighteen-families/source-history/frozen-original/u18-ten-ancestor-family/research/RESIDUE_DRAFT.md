# Preliminary odd-width residue calculation for G_n

Status: UNFORMALIZED arithmetic argument. No new residue or actual196-entry theorem is established by this file.

The accepted folded source is
G_n=([1,3,0,12,8,7,12,18,12,18] ++ copies [12,18] n,some12),
with width21+4*n. Any canonical realization z has odd width, with10+2*n paired positions and center digit6.

Because10^2 is congruent to1 modulo99, and reflected positions of an odd-width number have the same parity, the intended generic identity is

z mod99 = (sum over paired positions of q_i * (if i even then1 else10) + 6) mod99.

For this specific word the fixed ten-pair contribution is613. Each additional [12,18] block contributes12+10*18=192. Hence the proposed formula is

z mod99 = (619+192*n) mod99 = (25+93*n) mod99.

For n=6+11*s this becomes(88+33*s) mod99. The modulo11 condition is satisfied, while modulo9 becomes(7+6*s) mod9. The actual196 residue at age90+88*s is predicted to agree: this age is0+4*s modulo6, and the accepted Foundation theorem supplies divisibility by11 after age6. Once the initial residue equality is formally established, the original modulo9 doubling and divisibility-by11 preservation should give equality for all future time t.

The source/U widths for n=6+11*s are45+44*s and48+44*s. These arithmetic expressions do not prove literal196 canonical equality or a global first-hit history.

Remaining mathematical obligations are the exact odd-width canonical-to-folded modular identity, evaluation of the repeated two-symbol block for every n, the actual196 phase evaluation, and composition with the accepted original orbit congruences. These are not assumed by U18TenAncestor. Agent625 was asked in Serotine17312 for an existing accepted ChargedCut API and original custody to avoid duplicating a general residue theorem. No response is assumed.

The exact Lean goal shapes, without admitted declarations, are preserved in RESIDUE_GOALS.lean.in. This source-only proposal does not alter the verified module or its six public endpoints.
