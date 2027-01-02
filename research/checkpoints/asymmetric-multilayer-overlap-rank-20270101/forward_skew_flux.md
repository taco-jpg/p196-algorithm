# Nonlinear packet flux signatures for the forward skew chart
2027-01-02. Follows forward_skew_rank.md and actual forward pulse commit c0775811d7d07e10dd799b7ca9c0749e38f37214. **Universal necessary condition on isolated packet renewal, not an existence result.** Unlike the eight-clock strict-sector saturation argument, this permits arbitrarily changing internal carry tapes.

Use actual q_i (symmetric raw tape), u_i,v_i directed outgoing carries. Compare two literal trajectories with the same physical width and G/F calendar over the interval in question. Their differences are a_i=delta q_i, b_i=delta u_i, c_i=delta v_i. Within the actual interior, the difference equations are exactly

 F: a'_i = 2a_i + b_(i-1)+c_(i+1)-10(b_i+c_i)
 G: a'_i = a_i+a_(i-1)+b_(i-1)-10b_i+c_i-10c_(i-1).

The G indexing is the actual shift of the reflection axis by one. These are difference identities, with no requirement that either carry is shared between the trajectories. In particular, switching carries is included.

## Local packet and necessary signatures
For an isolated packet in the physical low half, regard the differences of q and both carries associated to that packet as finitely supported Laurent polynomials A(x),B(x),C(x). Isolation means zero difference at both boundaries in every clock; any region with a carry run reaching another packet or the true center is not isolated. Pick a sufficiently large local window containing the whole packet and its shifted support, strictly inside the actual word. Summing the equations gives

 F: A' = 2A+(x-10)B+(x^(-1)-10)C
 G: A' = (1+x)A+(x-10)B+(1-10x)C.

The following exact restrictions survive nonlinear carries:
* At x=1, both clocks give A'(1)=2A(1)-9(B(1)+C(1)); hence A_t(1)=2^t A_0(1) modulo9.
* At x=-1, F gives A'(-1)=2A(-1)-11(B(-1)+C(-1)), while G gives A'(-1)=11(C(-1)-B(-1)). Thus after the first growth, the alternating sum is zero mod11 and every later isolated F or G preserves this.

Consequently a single raw unit perturbation, whose alternating sum is +/-1, **cannot return to a single raw unit perturbation at any translated physical index, even with either sign and any nonlinear internal carry history, after any G**, if its packet remains isolated. The old unit stock cannot be independently replenished in this geometry merely by letting the strict carries switch. This is an all-time necessary obstruction, not a bounded-depth experiment.

A pulse of two adjacent coefficients (such as [2,2] from the actual M11 forward control) has alternating sum0 and is not excluded by that condition. Its mass4 is a unit mod9. An exact translated same-sign return requires 2^T=1 mod9, i.e. T is a multiple of6 (powers mod9: 1,2,4,8,7,5). A sign-reversing return requires T=3 mod6. In particular a single eight-clock GF macro cannot return this packet with either sign; a 24-clock same-sign macro is not excluded. These conclusions require isolated packet recurrence, not a fixed global calendar.

## Exact boundary flux, including possible interaction
Let I=[l,r] be any fixed interior interval, define m=sum a_i, u=sum b_i, v=sum c_i on I, and A=sum (-1)^i a_i, B=sum (-1)^i b_i, C=sum (-1)^i c_i there. Write s=(-1)^l,t=(-1)^r. Summing without discarding any boundary terms gives

 F:
 m' = 2m-9(u+v)+(b_(l-1)-b_r)+(c_(r+1)-c_l)
 A' = 2A-11(B+C)+s(b_(l-1)+c_l)+t(b_r+c_(r+1)).

 G:
 m' = 2m-9(u+v)+(a_(l-1)-a_r)+(b_(l-1)-b_r)-10(c_(l-1)-c_r)
 A' = 11(C-B)+s(a_(l-1)+b_(l-1)-10c_(l-1))+t(a_r+b_r-10c_r).

Each equation follows by a one-index substitution in the literal difference sums. These hold for arbitrary internal carry differences and account for nonzero boundary flux exactly; intervals that reach the physical exterior or shifted true center must use their actual corresponding boundary conditions rather than arbitrary zero padding. Mod11 the G boundary flux is s(a_(l-1)+b_(l-1)+c_(l-1))+t(a_r+b_r+c_r). Therefore recovering an isolated unit-control role after a growth requires interaction across the packet boundary (or a different multi-site regenerated shape). This locates a necessary cross-packet control mechanism, instead of assuming arbitrary independent replenishment of each join.

The forward chart at M9 provides two adjacent raw edit controls and the M11 [2,2] pulse, with actual forward rank gain and variable literal quotient skew, but does not establish cross-packet flux recurrence or simultaneous exterior/center closure. No claim of Lychrel existence or globally recurring grammar. Companion Lean arithmetic draft is uncompiled in this runtime.
