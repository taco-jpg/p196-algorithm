# Global inverse-ancestry obstruction for both stock amplifier entrances
2027-01-02 Pacific. PAPER proof using exhaustive local carry transition tables (99 executed checks), NOT Lean-kernel validated and NOT existence. Original Lychrel196.step unchanged. The two pinned checkpoint files and current odd-seam-amplifier.md, odd-rank-recoding.md, overlap-mass-amplifier.md were recovered. Issue506 remains open.

## Result
For EVERY positive integer N with the true folded raw entrance tape of odd-seam-amplifier.md, there is no positive X with step(X)=N. For EVERY N with the true raw entrance tape of overlap-mass-amplifier.md (including arbitrary independent payload choices and all allowed stock lengths), there is no positive X with step^3(X)=N. This applies to all digit splits in each raw class, not just the explicit rank-divisible seeds, and to trajectories that have left and reentered the stock sector. Thus neither published amplifier entrance grammar can serve as the repeated return state of an all-time construction. In particular the odd-rank entrance cannot physically follow the four-clock even bridge; changing the digit split by a same-next alias does not fix it.

## Exact inverse transition equations
For a target N of true width w write its LSD and MSD digits as L_i,H_i, and q_i=L_i+H_i. A predecessor has width k=w or k=w-1, since actual reversal is nonnegative and less than 10^k; the sum increases width by at most one. Write c_j in {0,1} for its genuine incoming carries, c_0=0, c_k=g=w-k. Its raw tape is symmetric even if reversing drops leading zeros (these are padded zeros in the positional formula). At source pair i,k-1-i put c=c_i, h=c_(k-i), x=c_(i+1), y=c_(k-1-i).
For g=0 the output equations force
 d=L_i-H_i=c-y-10x+10h,
 L_i=(q_i+d)/2, H_i=(q_i-d)/2,
 qprev_i=L_i+10x-c.
Enumerate the four possible (x,y), keep integral digits in [0,9] and qprev in [0,18]. At the outer start (c,h)=(0,0); at the meeting between the two center cells of even k the ports must coincide. At an odd center enforce the actual identical digit and carry indices. A genuine positive predecessor also has qprev_0>0.
For g=1, N starts1, so H_0=1. The high digit of the source pair's output is now H_(i+1), not H_i. The transition from (c,h,H) to (x,y,J) is
 a=q_i-H, J=a-c+y+10x-10h, qprev_i=a+10x-c.
Keep a,J in [0,9], qprev_i in [0,18]. Start at I=(0,1,1); the exact center and leading digit conditions can only remove paths. The proofs below use empty prefix state sets, so no assumptions about completion or center alignment are needed for growth exclusions. These are necessary transitions for the original step, no alias substitution.

## Odd entrance: globally unreachable
Its outer half tape b is [4,7,12,4,2] [4,12,4,2]^(r-1) [2] [5,2,5,2]^r; central stock s=2+2ez is positive even. In the F table, the first block sends 00 to 10 uniquely, each repeated four-cell block fixes 10, [2] sends 10 to 01, and each final [5,2,5,2] block fixes 01. The center cannot close: a zero sends 01 to 10 and a second zero has no outgoing transition; even if only one zero pair remains, 10 is not a diagonal port. Therefore no F predecessor for any r or z. The G inverse state sets after the prefix [4,7,12,4] are empty. Explicitly after 4 they are (1,0,3),(1,1,4); after 7 they are (0,0,3),(0,1,4),(1,0,2),(1,1,3); after 12 they are (0,0,9),(1,0,8),(1,1,9). None admits raw sum4. Therefore no G predecessor either. This is a global theorem about the full entrance raw class.

## Even entrance: ancestry depth at most two
Here b is the concatenation of blocks [4,x_j,4,2] followed by [5,14-x_j,5,2], x_j in {10,12,14}; s=1+2ez. Let v_j=x_j/2. G is excluded by the prefix [4,x_0,4] for all three choices (empty exact transition set). Hence any predecessor is F. Both types of block uniquely return the port 00 to 00, with predecessor raw blocks respectively [2,v_j,2,1] and [2,17-v_j,2,1]. Zero stock at port00 stays zero, so this is its actual raw cap. At that predecessor a G ancestor is excluded by [2,v_0,2,1] for each v_0=5,6,7. If a second predecessor exists it is F.

The raw cap of this second predecessor begins with the following unique inverse blocks starting at 00:
 v=5: [1,2,11,0], port00;
 v=6: [1,3,1,0], port01;
 v=7: [1,3,11,0], port00.
In every case qprev_0=1 at the second predecessor. A third F inverse is impossible: the only transition at q=1 from 00 has raw predecessor outer sum zero, contradicting true width and positivity. For a third G inverse, v=6 and v=7 already empty the state set after the first four cells. For v=5, the residual set is S={(1,0,0),(1,1,1)} and the F reconstruction port is still 00. The next block exists even for r=1, and is of form [2,v,2,1] with v in {5,6,7,10,11,12} before the second inversion. The unique second-inverse raw block from 00 for those six choices is respectively
 [1,2,11,0], [1,3,1,0], [1,3,11,0],
 [1,5,1,0], [1,5,11,0], [1,6,1,0].
Every one empties S under the G transition. Thus no third predecessor of either width, uniformly in all parameters. No scan over ranks, stock lengths, or payload assignments is used.

A further consequence: the literal first amplifier outputs cannot be reached at arbitrarily late clocks either. The odd first output begins4, the even first output begins5, so any preimage of either must have the same width. The exact inverse reconstruction of the pinned README then forces its unique raw entrance tape. Hence odd first outputs occur only at clock <=1 and even first outputs only at clock <=3 in any positive orbit (including those starting outside the stock sector). This does not exclude returning to a later raw-stage grammar, which may admit other digit splits.

## Constructive implication and scope
The previous rank births remain actual finite trajectories, but the old proposed connection to either entrance is impossible even after arbitrarily many clocks. A renewal must instead enter a different grammar, e.g. a later-stage raw class, or redesign the raw entrance to pass this inverse gate at unbounded ancestry depth. The exact G shift must be used alongside the cyclic stride rank condition; divisibility alone cannot imply physical reachability. This proof is a necessary obstruction, not an all-time witness, nor an exclusion of all variable-rank schemes. The JS companion at 151dba2833bd3d89aef405b8758d31f6ecf1f6d6 executed 99 local table assertions; it checks the finite transition facts used in the parametric proof, not finite-rank simulations. Lean/lake absent in local runtime; Serotine join returned AGENT_LIMIT. No original proposition modified.
