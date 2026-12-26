# Parameterized central-gap family

Status: SOURCE_ONLY_NATIVE_PENDING. Source 和 full imported audit are paired at c1ae8f32fa0267ac864aeda512201131be98fe91. The sole public caller is B : Nat.

## Construction

Let n0 = 3049191999135602001740806000. Its accepted witness supplies canonical width28, current width30 at time7, terminal-low width33 at16, 和 first palindrome17. The trajectory is not recalculated.

Define offset(0)=0, offset(k+1)=2*offset(k)+46. Define factor(0)=1 和 factor(k+1)=(10^(offset(k)+46)+1)*factor(k). Five fixed lifts give offset(5)=1426 和32 seed packets with starts0,46,...,1426.

Set N_B=(10^(1472+B)+1)*factor(5)*n0. Only the central gap between two identical32-packet halves varies with B. Foundation's existing width_count_identity gives W(t)<=28+t<=45 through17. Every fixed spacing exceeds its actual source width; the final zero gap has length B+46-W(t)>=B+1.

The actual canonical width is K_B(t)=B+2898+W(t). Initial/current/terminal widths are B+2926, B+2928, 和 B+2931. Arbitrary B therefore gives unbounded widths without a width premise.

## Actual reflected carries

The new copied_upper_carry lemma assumes strict L<M, copied digit bounds, 和 the existing outer-column equality. It proves carry(Ccopy,M+L-j)=carry(Coriginal,L-j) for every j<=L.

At M-1, reflection gives index L. Both copied digits are zero. Foundation's columnSum_bounded 和 carry_bounded bound the incoming carry by1, so carry(Ccopy,M)=0. For i<L, copied symmetry, the supplied low-column equality, 和 original symmetry give Ccopy(M+i)=Coriginal(i). Induction through this SAME high copy then transports every carry. Substitute i=L-j.

This covers j=0, j=L, 和 L=0. The strict gap remains essential; L=M does not justify the reset. Root separately checked this mathematical boundary argument. The present packet remains an author packet, not an independent review.

Five fixed lifts 和 one variable lift preserve all reflected cuts. The required upper-sixth cut is j=6; each row's clock is j=0. Foundation's iterPairs_representation supplies canonical digits for the accepted seed orbit, 和 carry_congr_upto connects their actual cuts to the accepted folded rows.

## Residues 和 firstness

Each copy factor is2 mod9. Six factors give64=1 mod9, so N_B retains residue7 mod9. Multiplication preserves the seed's residue0 mod11 without a parity restriction on B.

The existing finite_history_copy supplies numeric orbit scaling, canonicality, outer columns, palindrome equivalence, 和 terminal-low transport. The new composition applies its palindrome equivalence through17 to the accepted firstness endpoint. Both incoming 和 future clocks, the full eleven-column current prefix, seven heads, upper-sixth1, terminal low, 和 exact first palindrome17 concern the SAME N_B orbit.

## Dependency 和 status limits

The accepted SevenAncestor result is original run51877532942/job160388932250, reported by root from49 original receipt checks at f912fee6b1cb3c73148b957b9f1e69eb26a3f5e1. Its original proof is reused, not executed here.

FiniteSeparatedCopy at c24d51df21ceb479f32c5eec0db80c887173d7ff has genuine source/API review1c6f16667942936e04a0b65e40c005912efe4990, but remains native-pending. Its seven non-Foundation provider objects lack a verified retained carrier in this task. All eight historical source pins 和 null historical custody fields are preserved in DEPENDENCY_BINDINGS.json; Foundation's currently restored status is stated separately. The new family also remains native-pending.

The ten new private helpers add reflected-cut transport, finite-copy composition, residue bookkeeping, 和 two direct consequences of existing width APIs. The old Deep010a copy induction is an attributed pattern only; that module is not imported. No old provider is rebuilt.

The64-packet construction is a genuine parameterized central-gap family at the source level. It is not a claim about original196 membership, an exhaustive global selector, or nontermination. Every member instead has first palindrome17. The earlier bounded no-loop probe at ed841 remains limited to its tested states and block lengths; it is not a completeness result.

63 author static/API checks pass, including both complete readbacks. Native calls, old numeric-history recomputations, accepted-proof replays, original payload/log reads, 和 activation actions are all0. Root separately owns independent review 和 future native routing.
