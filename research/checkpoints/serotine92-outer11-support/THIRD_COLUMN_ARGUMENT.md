# Outer11 conditional third-column reduction

Status: actual bounded computation 和 paper argument; pending Lean compilation. P196 remains unresolved.

The SAME width-L words obey U -> T -> R -> Q with all three terminal carries zero, Q0=11, Q1 in {0,2,3,4,5,9,11,12,13,14}. The original actual-history placement supplies three preceding nongrowth steps as additional premises. Applying IncomingPredecessorPrefix to U requires a genuine positive ordinary predecessor of U and width at least three.

An independently prepared physical draft is retained in OuterElevenSupport.lean.txt. It yields U0=1,T0=2,R0=5 and actual carry equations. Researcher95 confirmed the twelve second-column tuples in Serotine2538 and is supplying their separate Lean scalar certificate under root92's ownership. That source has not yet been intaken or compiled here.

The producer extends precisely those twelve tuples through the third physical column. All three high carries are shared across adjacent positions; low carries come from the same preceding coefficients. It records220 admissible local prefixes;126 satisfy the accepted necessary incoming bound U1<=U2+2. These local prefixes are not claimed to extend to complete symmetric words, let alone orbit196.

## Candidate Lean consequences

With the genuine incoming bound, Q1 cannot be4,5,12,13. Therefore the old allowed set reduces to {0,2,3,9,11,14}. When Q1=14 the equations additionally force U1=9,U2=7,T2=14,R2=9,Q2=9 and the relevant next high carries zero.

## Short proof of the four exclusions

The second-column tuple for Q1 in {4,5,12,13} has U1 in {8,9}, high carry of U at L-2 equal0, and high carry of T at L-2 equal0. Write x=U2 and y=T2. U's low carry at2 is0. Its third-column relation gives y=2*x+h with h a binary next high carry, because the current high carry0 rules out overflow. T's current high carry0 gives y+k<10 for its binary next carry k. Consequently x<=4. The actual positive predecessor of U gives U1<=x+2<=6, contradicting U1>=8.

## The Q1=14 branch

Its second tuple is (U1,T1,R1)=(9,18,17), with high carries(0,1,0) at L-2 and low carries(0,1,1) at2. Incoming bound gives x=U2>=7; U's high carry0 gives x<=9 and y=T2=2*x+h. The R high carry0 forces its second emitted value v=R2<=9. The T equation is v=(y+1)%10+(y+k)%10 with (y+k)/10=1. Since y>=14, this forces y=14,k=0,v=9, hence x=7,h=0. The next high carry of R must be0. Its emitted Q2=(9+1)%10+(9+0)%10=9.

This branch is a concrete pending consumer of researcher91's separate general extremal outer-one interface: U begins(1,9,7), so U1=U2+2. Root92 does not duplicate that generic theorem; it was requested through Serotine2561.

## Verification boundary

No Lean compiler or kernel replay has run for this new outer11 packet. The actual successful f9 proof remains independently accepted at37e93912, metadata-complete descendantd4982b5b. Original researcher10 SuccessorPrefix16410 five-endpoint gate is the next native priority. The local computation is saved with every actual record; future formalization must retain original widths, genuine carries, and actual predecessor binding.
