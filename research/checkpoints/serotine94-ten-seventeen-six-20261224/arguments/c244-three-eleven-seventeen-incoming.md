# Incoming profiles for [3,11,17]

This source concerns the supplied physical edge t → s and the literal prefix s=[3,11,17]. It does not choose a canonical word or assert an occurrence on the orbit of 196. All results retain the supplied words, widths, admissibility, and physical maps.

## Exact statement

The full7 theorem retains admissibility of t and s, the original edge and target prefix, source width at least5, and target width at least6. It returns both modes. In the nongrowing mode, LT=LS and t begins [1,15,18], with low carries (0,1,1) and reflected carries (1,1,0). In the growing mode, LS=LT+1 and t begins [12,8+9A,9+9B], where A=carry t(LT−1), B=carry t(LT−2), and C=carry t(LT−3). The low carries are (1,A,B). The complete correlations are A≤B and B=0⇒C=0; each of A,B,C is a bit.

The full10 theorem adds a supplied edge u → t and admissibility of u. It retains those premises and the complete full7 record, then concludes that the growing mode holds. The full0 theorem supplies a closed finite physical witness with second cell17, refuting the unsupported second-eight-only restriction.

## Widths and the same local equations

Admissibility and the target prefix give LS≥5 using the existing prefix-width theorem. If LS=5, the third cell is central and must be even, contradicting17. Thus LS≥6. The physical width equation is either LS=LT or LS=LT+1, hence LT≥5. All local cell and carry indices used in the proof are in range.

For each of the first three source cells, the proof takes the existing local_facts of the same t and LT. The reflected indices LT−1−1 and LT−1−2 are normalized explicitly to LT−2 and LT−3. No row from a different word is substituted. The global carry is a bit by carry_bounded, and the two physical modes are analyzed separately.

## Nongrowing mode

The first emission is 3=X mod10+(X+H) mod10 and the reflected quotient is0. Its unique bit row is X=1,H=1, with low quotient0. The second emission11 and reflected quotient1 give the existing exact scalar row X=15,H=1,low quotient1. The third emission17 with incoming low carry1 and reflected quotient1 gives X=18,H=0,low quotient1. The proof combines these equalities with the literal physical width equality to build the complete nongrowing record.

The second-cell scalar source is copied literally from accepted source18379. This is declared private source provenance, not an imported private theorem or a claim of new native acceptance.

## Growing mode and the necessary correction

The outer overflow equation forces the source head12 and first low carry1. The shifted second emission gives X=8+9A and the next low carryA. It does not force A=0: the reflected first carry can be1, and the source second cell can therefore be17.

The third equation is
17=(X+A) mod10+(8+9A+B) mod10,
with B=floor((X+C)/10), X≤18, and A,B,C bits.
If B=0, then X+C<10. A=1 would require a remainder10, which is impossible. Thus A=0, X=9, and C=0. If B=1, the two values of A both leave X=18, with C free. Therefore X=9+9B, the low quotient isB, A≤B, and B=0 implies C=0. The three possible pairs (A,B) are (0,0), (0,1), and (1,1). The source retains all three, along with the free reflected-third siblings in the B=1 cases.

The implementation uses isolated Nat scalar lemmas and explicit bit splits. The selected R1 only makes introduction of the final implication premise explicit. No compiler failure is claimed for the preserved R0 draft.

## One additional supplied edge

Admissibility of t follows from admissibility of u and the supplied u → t edge. If the nongrowing alternative held, t would have head1 and second15. Since LT≥5, the physical width equation gives LU≥2. The accepted public theorem one_head_second_le_ten, applied to the same u, LU, and emitted head1, bounds the second emitted cell by10. The supplied edge identifies that emitted cell with t1=15, a contradiction. This excludes only the nongrowing arm and retains the complete incoming record.

The accepted supplier is source18379 with its original object descriptor1440968 bytes and SHA2569e1d1584c1bf9e0382c04a574558c2c1f5780c919d9fbad76efa6a00963f8774. Its original success is already present in the executed historical230 restoration descriptor. This packet performs no accepted recompilation, replay, object acquisition, or registry admission.

## Finite counterexample to the rejected restriction

Let t=[12,17,18,18,17,12]. The complete carry sequence is [0,1,1,1,1,1,1]. The extended output is [2,8,9,9,8,3,1], whose folded sum is s=[3,11,17,18,17,11,3]. The source has width6 and grows to width7. Both profiles are admissible, s has prefix[3,11,17], and t has second cell17. A closed Lean theorem states the whole physical witness, total carry1, second17, and the three reflected carries1. The theorem uses finite decide proofs and the accepted physical admissibility theorem. Native checking of this new theorem is pending.

## Custody and status

The source closure has five project nodes and five project-import edges, plus the existing Foundation import of Std. The first three source records are literal accepted Foundation, PrefixObstruction, and PhysicalTransport records. The fourth is accepted18379 with its complete original source/object/receipt metadata. Only the new incoming module is fresh. Full7, full10, and full0 audit examples and qualified queries are preserved in order. Pure JavaScript source, interface, scalar, and conservation checks are author checks; they are not Lean execution or independent source review. No native acceptance or actual196 occurrence is inferred.
