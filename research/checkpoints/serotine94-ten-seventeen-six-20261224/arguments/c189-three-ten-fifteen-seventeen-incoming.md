# ThreeTenFifteenSeventeenIncoming: complete generic and late cover

Status: SOURCE_ONLY_NOT_RUN. This packet is outside the fixed34 cohort. It
contains one new module, two public endpoints, and full argument counts7 and8.
It does not claim compiler, official replay, imported type audit, or original
provider acceptance. The separately frozen fixed lookup theorem is also
source-only pending native verification.

## Exact source relation

Let p be one admissible source row of width L>=3. Write low_i=carry p i and
high_i=carry p(L-i). Assume its exact nextColumns outputs at columns0,1,2 are
3,10,and either15 or17. The generic cover retains the entire Admissible input,
width bound, low_0=0, all three output hypotheses, the top carry, the exact
nextWidth split, all relevant incoming digits, and all correlated low and
reflected carries. No new successor row or existential history is introduced.

The only original arithmetic suppliers are the public Foundation carry bound,
folded carry transition, ordinary no-overflow column law, growing outer law,
and growing interior law. Every column fit is established before its call.
The source uses six private scalar declarations so that the arithmetic stages
have separate declaration budgets. No resource option is raised.

## Complete nongrowing arm

When the top carry is0, the first ordinary column equation is
3+10*low_1=2*p0+high_1, with low_1=p0/10 and high_1<=1.
This gives p0=1, low_1=0, high_1=1.

The second equation is
10+10*(low_2+1)=2*p1+high_2, with low_2=p1/10 and high_2<=1.
It gives p1=15, low_2=1, high_2=0.

The third equation is
out2+10*low_3=2*p2+1+high_3.
The retained reflected transition is0=(p2+high_3)/10, and
low_3=(p2+1)/10. With out2=15 or17, these force low_3=0 and
high_3=0, leaving exactly:
- p2=7 and out2=15;
- p2=8 and out2=17.

The resulting low ports are(0,1,0), reflected ports(1,0,0),
and nextWidth p L=L. These are necessary alternatives; no whole-word
realization is asserted.

## Complete growing arm, including second16

For top carry1, the outer law is3+10*low_1=p0+1. The reflected
outer transition1=(p0+high_1)/10 is essential: together with
low_1=p0/10 it yields p0=12 and low_1=1.

Set u=low_2. The second growing law and both transitions give
p1=7+9*u and high_1=u, with u<=1. Thus both second7 and second16
are retained. This explicitly corrects the incomplete informal sketch
preserved in the root work-in-progress packet.

The third growing law initially reads
out2+10*(low_3+u)=p2+(7+9*u)+u+high_2.
Cancelling the common10*u gives
out2+10*low_3=p2+7+high_2.
Together with low_3=(p2+u)/10 and
high_2=(p2+high_3)/10, the complete alternatives are:
- p2=8, low_3=0, high_2=0, out2=15;
- p2=17, low_3=1, high_2=1, out2=15;
- p2=9, u=0, low_3=0, high_2=1, high_3=1, out2=17.

The high_3 bit remains free in the first two arms. The source does not
identify it with u or silently set it to0. The growing cover retains
nextWidth p L=L+1, the low_2 bound, all three alternatives, and the
complete second-column correlations.

## Exact late join to the existing fixed tree

The late endpoint takes the existing five-input public late_prefix_mem
supplier at the SAME canonical digit row and current time t>=100.
It obtains L>=3 and membership of wordPrefix(columnSum d L)3 in the
unchanged accepted FwdW3 tree. Its accepted source was authenticated as
blob184ab69243849aff1ccc1cf83d5f2e69abb19f5d at the historical original
commit5b5214b77174abf07e3b7429914164fd99096525.

The new proof calls the generic cover on that exact columnSum row.
It reuses three projections of the root's separately frozen eight-query
theorem, without recomputing a closure, enumerating a census, or replacing
any accepted invariant:
- [1,15,7]: fixed_prefix_lookups.1;
- [1,15,8]: fixed_prefix_lookups.2.1;
- [12,7,17]: fixed_prefix_lookups.2.2.2.1.

Each negative query is joined to the same retained membership proof through
the explicit length3 wordPrefix equality. The first two remove the entire
nongrowing arm. For p2=17 in the growing arm, u=0 would give second7 and
the third negative word; hence u=1 and second16.

The complete late result is the whole generic cover first, the whole
membership proof, the whole growing cover, and the additional implication
p2=17 -> p1=16 and low_2=1. It leaves the possible source prefixes
[12,7,8], [12,16,8], [12,16,17], and [12,7,9].
The saved positive tree queries corroborate this distinction but are not
treated as occurrence or converse-realization proofs.

## Exact preservation and verification boundary

Both root work-in-progress modules, their full audits, and all five
authenticated original fixed-tree source inputs are preserved byte-for-byte.
The new module imports ForwardPrefix and ThreeTenPrefixQueries only.
The root ThreeTenFourthScalar module is preserved as a separate pending
supplier and is not re-proved or imported for this classification.

The audit applies each complete public interface in its original binder
order and queries the qualified public declaration. New scope is1module,
2endpoints, full15. The original root scope2modules/3endpoints/full24 is
separate, so an optional combined source inventory would have3modules,
5endpoints, full39, before any future actual-history consumer.

All checks in this packet are author source/API/text checks. No Lean
execution, kernel replay, native proof admission, original endpoint fetch,
opaque payload read, ref mutation, controller change, or new finite census
was performed. The full native status is NOT_RUN. Independent source review
is pending. Actual predecessor selection, caller-clock transport, and
same-history fourth-scalar instantiation remain separate obligations.
