# Finite first departure from the ordinary mirror-nine state

Status: SOURCE_ONLY_NATIVE_PENDING. Two new modules export full20, full19 and full9 endpoints, totaling48 explicit arguments. The selected silent14 packet3514e237 is unchanged.

## Actual finite boundary

The mirror state has previous v=9; v low/high1/0; q low/high0/1; p low/high0/1. The oldest growing terminal carry does not by itself contradict that state. Instead, admissibility and q's actual nongrowing clock give

    0 = carry q W = (q0 + carry q(W-1))/10,

so q0<=9 and carry q1=q0/10=0. A mirror state at cut V would give carry q(W-V)=1. The retained width equality V+1=W makes this precisely carry q1=1, a contradiction.

The full19 theorem uses ordinary finite induction over the actual range start..V. At each nine coefficient it applies the existing full20 mirror_nine_column_transfer, retaining the complete current column and following state. Either it has already selected the least non-nine position or it advances one column. The all-nine alternative at V is excluded by the actual q boundary above. The endpoint returns the least index, its state, every earlier complete four-row nine column, and the full point profile.

Only start<=V is supplied at this generic boundary. It introduces no arbitrary external end value or centre assumption. Positivity of any mirror index follows internally from its oldest low carry1.

## Exact departure profile

Let alpha=carry q(W-(i+1)), beta=carry p(W-(i+1)), and gamma=carry v(V-(i+1)). These remain actual physical carries.

The oldest reflected recurrence at the state high cut0 gives v_i+gamma<10. At a non-nine position, v_i<=8. The actual previous9 and current oldest high0 make the growing delayed digit9. Since the current oldest low cut is1,

    q_i = (v_i+1)%10 + 9 = v_i+10.

The next oldest low carry is0. It cannot coincide with the oldest terminal growing carry1, so i+1<V is derived. The next q low carry is1. Its nongrowing cell, with current low0/high1, gives

    p_i+20 = 2*q_i+alpha,
    p_i = 2*v_i+alpha.

The actual p reflected cut is1, so p_i+beta>=10. With alpha,beta<=1, this gives v_i>=4. The p emission gives

    d_i+10*(next_low_p+1) = 2*p_i+beta.

| v_i | q_i | p_i | next p low | d_i | Actual cut conditions |
| --- | --- | --- | --- | --- | --- |
| 4 | 14 | 9 | 0 | 9 | alpha=beta=1 |
| 5 | 15 | 10+alpha | 1 | 2*alpha+beta | alpha,beta remain actual bounded carries |
| 6 | 16 | 12+alpha | 1 | 4+2*alpha+beta | same |
| 7 | 17 | 14+alpha | 1 | 8+2*alpha+beta | same |
| 8 | 18 | 16+alpha | 1 | 12+2*alpha+beta | same |

Thus the v>=5 formula is4*v-20+2*alpha+beta. One preliminary coordination message transcribed the coefficient incorrectly as2*v-10. That message was corrected before source construction; no Lean source contains the wrong formula.

Gamma is preserved as the physical reflected oldest bit and bounded by1. These are necessary correlated cases, not independent realizability.

## Actual original196 attachment

The full9 theorem calls the frozen silent14 actual theorem once on exactly the supplied k,d,W and the unchanged hypotheses. Its nine arguments remain k,d,W,hd,hW,h0,h1,h2,h3. All66 result facts and77 constructor components are copied literally.

The new guarded fact uses only the physical oldest9 successor arm of the prior silent14 profile. It obtains MirrorNineState at i+2 from that exact arm; the two and eleven arms contradict the branch selector internally. The parent i+4<V supplies start<=V. The new endpoint selects a least j>=i+2 on the same v,q,p,d and preserves all prior joins, yielding67 facts/78 components. It adds no caller age, width, centre, bit, future-palindrome or Source35 forward premise.

## Reuse and source boundary

The generic module imports only the sealed first-fourteen/silent-nine generic module. Its finite induction uses that module's public mirror_nine_column_transfer. Its local arithmetic uses the existing Foundation folded_carry_transition, folded_delay_update, folded_emission_overflow, next_column_no_overflow and carry_bounded laws. Accepted proofs are not rerun or rebuilt.

Fresh bounded issue505 inspection covered141 comments. The held R1293671ef public E8/17 U12 interfaces require the extra nongrowing edge and terminal ports already documented in3514. The current R129 record describes different selected first-U exit interfaces. Two attempted historical canonical paths returned404; this packet makes no repository-wide absence claim. Root announced the exact full20/full19/full9 scope in owned comment8070813629 before source construction.

Root's supplied-forward Source35 restriction and the frozen current native scopes remain separate. The proof sources, full statements and imported audits are uncompiled. Source checks and polynomial identities do not establish Lean elaboration.
