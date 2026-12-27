# Spatial first moment: actual identity and scalar obstruction

## Actual equation

For a row q=[q_0,...,q_(w-1)], moment(q)=sum_i i*q_i. The forward carry word lists outgoing quotients in source order. The reverse carry word is reversed back into that same source order before taking its moment. Write J=moment(q), J'=moment(dst), S=sum(q), S'=sum(dst), K_L/K_H for the two carry counts, M for the sum of the two source-oriented carry moments, c for scalarCarry, H for the actual reverse exit, d for scalarDigit, g=clock, and a=advance.

The exact balanced identity is

J' + a*S' + 9*M + (1-g)*c + (1+9*g)*K_H + g*w*d
= 2*J + K_L + (1-g)*H + 2*a*w*d + g*S.

The source proves this for the full actual edgeB, using its two normalization exit equalities and the accepted gauge-window/crop representation. caps_moment_exact applies it to each of the240 actual rows, including the target((239+1)%240)=0. No shorter period or equality between the three bases is used.

The underlying bidirectional identity is

J(U)+J(V)+9*M+c+K_H = 2*J(q)+K_L+H.

The +H term is essential. Reversing the high scan changes its position-zero boundary term. The raw window shifts the high normalized word by one exactly when g=1. Moving phases remove the first raw coefficient and add S' to its moment; stationary phases remove the last scalar cell and contribute2*w*d. These operations explain every width term above.

## Exact retained arithmetic outcome

Issue505 reservation8130978733 followed the full387-comment overlap check and focused source searches. Existing D13 directional checksum and pair-ceiling work was identified and left unchanged. The new program/input were remotely retained before the sole integer-only call.

Original INPUT c8991e5ecac7984555a9f381a373a4826b8ed69b and PROGRAM16eccc7cb3ff5ec873bc1f03727e55e6a5c6e2f7 produced RESULT3c468ee87f5d1e6b12ea960cda3cda27bd6aba66,303396 bytes, with EXECUTION3a894f687aef49a2b729ffb1222d4a5811fb5640. No normalization or physical predicate was evaluated.

For the previous constant K_L=11 split, the cyclic modulo9 affine coefficients are both0. Therefore this modulus supplies no width exclusion for that scalar assignment. This is not a cap witness.

At width23, every one of the240 retained S/K/E/O rows admits explicit integer first-moment budgets. The source copies the saved nine-field budgets and proves their finite inequalities/equalities in15 parts of16 phases. Total masses and total carry counts and both parity masses are unchanged; the directional split varies. The row moments are2277..2366, low counts1..12, and high counts12..22. Every row retains the actual boundary bits derived from the existing fixed schedule. The checks include:
- both directional normalization mass equations;
- the forward and source-oriented reverse normalization moment equations;
- binary carry-count and fixed-exit carry-moment bounds;
- normalized digit-moment capacity bounds;
- row-moment parity and even/odd capacity bounds;
- the full spatial temporal identity and cyclic budget240=budget0.

## Precise limitation and next missing condition

The first-moment source is an actual-edge necessary condition. The companion finite theorem is a scalar-budget witness only. The carry counts may differ from the earlier illustrative constant11 split. It supplies neither a common coefficient word nor quotient-correlated low/high carry words, nor a temporal edge. The moment capacity inequalities in the finite theorem are explicit checked numerical inequalities; this packet does not add a general extremal-capacity theorem.

Thus aggregation through the first moment still fails to exclude the retained mass/charge assignment. A useful next constraint must impose the local shared-coefficient quotient relations (and their nine-run reset correlations), or an actual temporal coefficient equation not implied by these scalar equations. Existing D13 reset-one results cannot be silently applied to arbitrary actual W20 boundary ports or upgraded to a whole-row interior ceiling.

Both new Lean sources remain SOURCE_ONLY_NATIVE_PENDING. No compiler, fixture, hosted process, original endpoint, or consumed physical graph was invoked.
