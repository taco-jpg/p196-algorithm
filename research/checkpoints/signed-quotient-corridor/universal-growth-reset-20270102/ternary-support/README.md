# Restricted ternary growth-reset support: three-link obstruction

This is an exact original-decimal obstruction for one genuinely restricted support of the universal growth-reset inverse grammar. It is not a full-support measure argument, a local counting extrapolation or an all-time existence proof.

Use the actual growth-epoch chronology from the universal growth reset: an original width-M N grows to Y, and W=A(Y)=11D, with D of true width M. The next growth source has width M+1. Assume M>=4 so two ordinary reflected pairs exist. At every chosen reset require that every ordinary D reflected pair (LSD digit first) belongs to
    S={(3,3),(6,6),(0,9),(9,0)},
the outer pair is matched3 or matched6, and the actual reduced center if odd is divisible by3. Every digit is therefore divisible by3. This support excludes both matched0 and matched9 and hence the known internal five-pair blocker, without arbitrary finite-prefix filtering.

## Exact carry gradient at the next epoch

Set L=M+1. Since D leads3 or6, W=11D has true width L. Write multiplier carries c_0=c_L=0, with actual digits
    w_i=d_i+d_(i-1)+c_i-10c_(i+1), 0<=i<L
where d outside 0..M-1 is zero. Define r_i=c_i-c_(L-i). The genuine raw sum q_i=w_i+w_(L-1-i) satisfies modulo3
    q_i = r_i-r_(i+1) (mod3).
Every r_i is in [-1,1], r_0=0.

If W itself grows and next reduced D' has all digits divisible by3, then its old raw q_i is divisible by3 by the universal reset formula d'_i=q_i-9 f_(L-i). Hence r_i=r_(i+1) modulo3, and the difference bound forces all r_i=0 by induction. This is exact *reflected* multiplier carry symmetry c_i=c_(L-i), not equality of the two outgoing bits at an individual mirrored pair.

If W instead has one actual flat before growing, write its true flat carries e_0=e_L=0 and s_i=e_i-e_(L-i). Its output X has unchanged width L and raw q'_i satisfying
    q'_i = 2 q_i+s_i-s_(i+1) (mod3).
If next D' has all digits divisible by3, then 2r_i+s_i has constant residue0. Since 2=-1 mod3 and s_i,r_i in [-1,1], it follows that s_i=r_i exactly at every cut. This argument includes the true center in the full index identities, and does not assume a freely chosen interior carry.

## Head6 is followed by head3 with matched3 second

If D begins and ends6, W's actual outer raw is 12+c_M>=12, so W is the next G source. Its reduced next head is q_0-9=3+c_M. The carry symmetry above gives c_M=c_1=0, since the old units6 emit no multiplier carry. Thus the next D' has both outer digits3.

At the second D pair (x,y) in S, let h=c_2=c_(M-1) by symmetry. The actual multiplier low and high digits are 6+x-10h and 6+y+h, respectively, both in [0,9]. This explicitly relates low outgoing to high INCOMING, not high outgoing. The exhaustive exact alternatives are:
* (x,y)=(3,3), h=0, raw q_1=18. Both original outgoing carries at q18 must be1, giving D' pair(9,9), forbidden.
* (x,y)=(9,0), h=1, raw q_1=12, giving D' pair(3,3).
The other two pairs give an invalid high multiplier digit. Consequently head6→head3 always gives second pair(3,3), or leaves the support.

## Head3 to head3 also produces matched3 second

For D beginning and ending3, W's outer raw is 6+c_M<=7, so its next step is flat; its actual X has outer raw 12+2c_M+e_M>=12 and therefore grows immediately. There was exactly one additional F before the next G source, not an imposed calendar. The next supported reduced head is 3+2c_M+e_M, equal to3 or6. Head3→head3 requires c_M=e_M=0, while head3→head6 requires both1. In either case the next outer pair is matched because the final old raw is strict high.

For the head3→head3 branch, the second D pair (x,y) in S has multiplier digits 3+x-10C and 3+y+H, where C=c_2, H=c_(M-1). Their sum w=6+x+y+H-10C is the original W second raw. The actual flat outgoing low E=e_2 and incoming high K=e_(M-1) give literal digits w-10E and w+K, as e_1=e_M=0. The exact gradient equality gives C-H=E-K. Checking the four symbolic possibilities in S:
* (3,3) and (6,6) make w>=12 and cannot have upper flat outgoing0.
* (0,9) makes the high multiplier digit exceed9.
* (9,0) forces C=1, w=5+H in [5,6], E=0. Then 1-H=-K entails H=1,K=0; w=6. The flat second raw of X is 2w+K-10E=12, so the new reduced second pair is matched3.
No additional clock or cap variant is examined.

## Exact short chronology obstruction

A head3 D with second pair(3,3) cannot have c_M=1: its high multiplier sum at that column is 6+c_(M-1)<=7. It therefore cannot take the head3→head6 branch. It also cannot take head3→head3, because that branch forces current second pair(9,0).

Thus head6→head3 and head3→head3 always end in a state with no further supported link. The only remaining branch head3→head6 can be followed by head6→head3 at most once. Consequently **no chain of three successive growth-epoch links** lies wholly within this support, regardless of its interior, true parity, initial age, or whether any intermediate palindromes are allowed. Every actual positive orbit supplies infinitely many genuine growth epochs (it is strictly increasing and unbounded), so an all-time finite-seed construction cannot remain within this restricted source support. This does not exclude the broader reduced grammar, a support allowing matched9 or matched0, an outer 09/90 phase, other digits, or an orbit that leaves this support.

The companion Lean source proves the bounded residue-gradient inductions, exact local ordinary carry alternatives and the no-three-links abstract necessary relation. The connection to the actual original numeral, width, and chronology is the mathematical adapter above using the established universal reset theorem, not an imported original-definition Lean theorem. No existence result.

Verification receipt: exact source 187ddd69802f599529ab6f8dd00b7aa1e1224058 passed strict Lean 4.19.0 (warnings as errors) and official lean4checker, both exit0, all eleven printed endpoints using only propext, Classical.choice, Quot.sound as applicable. Original paper adapter scope unchanged.


## Consolidated full digitwise-multiple-three support, for the same matched3/6 exterior

By the exact reset inverse grammar, every reflected pair of a digitwise-multiple-three D is in the above S or is (0,0) or (9,9). Allow **both** extra types, still requiring outer matched3 or6. The gradient argument, actual widths and clocks above are unchanged. Instead of two overlapping alphabet variants, the following exact analysis handles the whole enlarged palette.

Head6→head3 still has c_M=0 and the true multiplier symmetry h=c_2=c_(M-1). The added second pair(0,0) is legal with h=0 and raw12, so outputs matched3. The added second pair(9,9) itself is impossible here because its high multiplier digit exceeds9. As before, the old second matched3 yields raw18 and its next reduced pair is matched9 (now allowed), while old (9,0) yields raw12, matched3. Thus the new state is head3 with second matched3 OR matched9.

Both such head3 states are dead in the enlarged support. The matched3 case is already proved. For matched9, actual multiplier sums12 and12+H force C=c_M=1; the true W second raw is 4+H<=5, so the upper flat outgoing e_M=0. Consequently the next reduced outer digit would be 3+2c_M+e_M=5, forbidden. In particular allowing matched9 alone does not make a recurrent head6 branch.

Head3→head3 still forces c_M=e_M=0; the newly allowed second matched9 is impossible, whereas (0,0) gives C=E=0, H=K by equal gradients, W second raw6+H and X second raw12+3H. Thus it outputs matched3 or6. Together with the prior (9,0)→matched3, this is the whole new branch.

Head3→head6 forces c_M=e_M=1. The actual second multiplier digits 3+x-10C and 3+y+H-10 must be literal, and the upper flat digit w+K-10 must also be literal. Among all six pair types these equations require (x,y)=(6,6), C=0,H=1,E=0,K=1, W second raw9 and X second raw9. The next reduced second pair need not be restricted further for this proof.

Define a discrete head/second reserve: head6 has reserve1; head3 with second matched3 or9 has reserve0; head3 with second matched6 has reserve2; other supported head3 states have reserve3. On every genuine supported growth-epoch link this reserve strictly decreases by the three exact branches just proved. Therefore no **four** successive supported growth-epoch links occur, independent of all interior payload and true center. This is now the full digitwise-multiple-three pair palette under the matched3/6 exterior, not an exclusion of other exterior phases or arbitrary numerals.

[GrowthResetTernaryFull.lean](GrowthResetTernaryFull.lean) imports the preceding local core and proves these exact extra branches, reserve decrease and no-four-links theorem. Exact blob 44b9c8b28420e5b02e7b3d8941c13b7e92b6a7a0 passed strict Lean 4.19.0 and official lean4checker, both exit0; all six public printed endpoints use only standard propext, Classical.choice, Quot.sound as applicable. Compile GrowthResetTernarySupport.lean then GrowthResetTernaryFull.lean with LEAN_PATH set to this checkpoint directory. The original numeral interpretation remains a paper adapter, not a fully formalized original-definition proof. No Lychrel existence or general impossibility claim.
