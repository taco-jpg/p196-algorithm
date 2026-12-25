# SmallPrefixDescent complete source

Status: source/API PASS; native verification pending. Independent review:077d413ce8df74c2e3f4ab055587b934f4550a69 (25 checks).

Full source:43de91186f7b97e9be1cf00bce4a29ca329935ec (18,819 UTF-8 bytes).
Module:P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent.
Sole import:ZeroGapNineZeroFourPredecessor26ea0f690a6d8875499922414fc7e2f3cbdfa939, pending in the same proposed packet.
Exact API:5240f7a4babc7f0df0d9d612c485fe3a1392c6f3.
Four ordered audits: eighteen_zero_nine_predecessor_entry; four_ten_one_predecessor_entry; two_five_zero_predecessor_entry; four_predecessors_of_eighteen_zero_nine_are_nongrowth.

## Extraction

The original f47ef8ea7a231805fe9d543fd7bb21c06b80b230 is uncompiled. Its complete EighteenZeroNineEntry block, four private helpers and entry proof are moved byte-exact:3,636 bytes including two trailing newlines. Only the surrounding namespace changes.
Route-only successor:9d5ffec4421221ba603fc12052f9e3545004e049 (7,552 bytes). It imports/opens SmallPrefixDescent, removes the moved block and entry audit, and preserves every route body. Reversible delta:d0ab123c09f80bb1e398dc141ce2ee5683d9c598; the inverse reconstructs f47 byte-for-byte.
The route remains excluded/native-pending; its original NeutralRunInverse cache gap is unchanged. No neutral grammar is imported or re-proved in SmallPrefixDescent.

## Actual 4,10,1 inverse

Suppose a supplied Admissible L a with L>=3 has nextColumns prefix4,10,1. If carry a L=1, the outer equation4+10*carry a1=a0+1 and actual reflected quotient force a0=13 and low1=1. Let h=carry a(L-1), k=carry a(L-2). The second actual emission and backward quotient give
(a1+1)%10+(13+h)%10=10,
(a1+k)/10=h,
hence a1=6+9*h. The third actual delayed digit is(a1+k)%10, at least5 for the binary actual h,k, so third output1 is impossible.
With terminal0, the three nongrowth quotient/emission pairs give source(2,5,0), low cuts1/2/3=(0,0,0), reflected cutsL-1/L-2/L-3=(0,0,1).

## Actual 2,5,0 inverse

Growth would force a0=11,low1=1. The second actual equations give
(a1+1)%10+(11+h)%10=5,
(a1+k)/10=h,
hence a1=3+9*h. Its actual delayed third digit(a1+k)%10 is at least2, contradicting target0.
Nongrowth gives source(1,2,10), low cuts(0,0,1), reflected cuts(0,1,0).
The source10 at index2 keeps outgoing carry1. Every returned bit belongs to the supplied source; no free inlet is chosen.

## Four supplied edges

The composition takes five supplied rows a,b,c,d,p, five widths A,B,C,D,P, earliest admissibility and A>=3, four exact nextWidth equalities and complete finite joins.
Foundation admissible_next/admissible_congr transports admissibility to the same intermediate rows. Width monotonicity establishes all index bounds.
From final p prefix18,0,9 the four entry calls return:
a prefix1,2,10; b prefix2,5,0; c prefix4,10,1; d prefix9,0,4.
All four full entry predicates are retained, so each terminal carry is0. The exact supplied width joins then give A=B=C=D=P.

This does not supply actual88's final hlow condition, a palindrome-side property, a first-hit descent, a contradiction, predecessor existence, or actual196 reachability. The conclusion is necessary structure for the supplied complete ancestry only.

## Source discipline

New arithmetic is isolated in narrow scalar omega lemmas. Actual physical proofs use carry_bounded, next_column_overflow_outer, folded_carry_transition, folded_delay_update, folded_emission_overflow and folded_emission_no_overflow from accepted Foundation8a865176625283648a8a20dd2411ed77670eb0a2. Delay indices are L-1/L-2; actual reflected inlets are L-1/L-2/L-3.
No finite table, inverse search, new invariant, native execution, original artifact/cache acquisition, active workflow, ledger or ref mutation occurred.
