# Four incoming edges into 10,13,6 or15 with a bounded fourth coefficient

Status: SOURCE_ONLY_NATIVE_PENDING. The selected source is a new generic proof; no actual predecessor is constructed by this package.

## Exact caller and result

The single full29 theorem takes the five supplied rows w,v,u,q,t, their widths W,V,U,Q,T, and one actual bit b. It retains Admissible for each of the four incoming rows, all four nextWidth equalities, and every full physical join w→v→u→q→t. The only width premise is7≤T. The target assumptions are t0=10, t1=13, t2=6+9*b, b≤1, and t3≤16. The conclusion is False.

The target row does not need an extra admissibility assumption: every required target coefficient is linked to the actual emitted row by the full final join. No source clock, late-time condition, palindrome premise, or extra incoming actual row is assumed.

The upper bound16 is essential to the stated scope. This package makes no exclusion assertion for target fourth17 or18. The previously proposed exact fourth6+9*c is covered whenever c≤1, but no extra corollary or actual231 wrapper is added here.

## Physical proof

The existing public outer_ten_large_second_forces_nongrowth from source50864499c100ec0ca70d3ef40dcf54af139a8561 forces the first clock. The physical nongrowing equations give q0=5,q1=6,q2=13+4*b. The fourth equation and t3≤16 give q3≤17.

If u→q were growing, the existing N2 growing_five_six_third_le_eleven would give q2≤11, contradicting q2≥13. Therefore that edge is nongrowing. Its physical equations give u0=2,u1=13,u2=6+2*b. At the fourth cell both the incoming low and reflected carries are zero; q3≤17 then gives u3≤8.

The 2/13 output excludes growth on v→u by the same Foundation argument already present in source99c30db544ed06847957e4e47244fbfb1a8883ba. Its nongrowing equations give v0=1,v1=6,v2=13+b, with fourth-cell incoming low/reflected carries1/0. The potential coefficient9 would emit9, contradicting u3≤8. Hence v3≤3.

All three nongrowing clocks yield Q=U=V=T. The final width join gives W≥6 internally. The existing all-clock N4 one_six_high_third_forces_fourth_at_least_seven applies to the supplied w→v edge and gives v3≥7, contradicting v3≤3. There is no need to assume or separately prove the final edge's growth.

These statements describe the Lean source. No Lean elaboration or native acceptance is inferred from the source/data checks.

## Exact supplier and helper reuse

The source imports the existing508 public nongrowth supplier, N2's public full7 bound, and N4's public full7 bound. It does not reprove either N2 or N4.

The complete private folded_step declaration is copied literally from508. The private two_thirteen_nongrowth proof is the complete existing nongrowth block from99c30 with exactly two leading spaces removed per line under an explicit private header. The whole donor bodies, exact spans, transformation, and reverse records are retained.99c30 is provenance only, not an imported dependency.

All twelve finite-cell calls explicitly normalize their numerical successor indices before omega. The source uses the actual b=0 or b=1 split where needed for the third coefficients. No new scalar or orbit enumeration is performed.

## Dependency status

Foundation8a865 is the exact historical source. Source508 is historically admitted; this package acquires or transfers no object authority. N4 source673f66619f52acd35fedf116da3c52bd00d17335 remains native pending. N2's failed historical source589138f6bfd6b49db5005b1d2b7c91c8bf20bb21 is preserved as history; its unchanged full7 public type is the interface used here. The selected repair identity and its current qualification are explicit in API.json and ImportClosure.json.

No provider archive, native process, accepted-proof replay, branch, workflow, or canonical build configuration is changed.

## Authorship and later use

Root proposed the four-edge obstruction and the broader fourth≤16 bound. /root/strip_states_review authored this complete Lean composition and the source packet. Current Gaps owns any separate actual231/original18 attachment. This packet supplies no such attachment and changes none of those frozen sources.
