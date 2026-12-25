# Mirrored nine-tail transport with a first exit

Status: complete source, independent source/API review 和 original native verification pending.

The actual entry state has q(i-1)=9, low(q,i)=0, back(q,i-1)=1; its successive rows have current low/back cuts(1,0),(1,0). One growth is followed by2 nongrowths, with the third successor coefficient at i at most9. Reflection at i-1 derives back(q,i)=1 from (9+back(q,i))/10=1 和 the genuine carry bound. No public current-back premise is added.

For the first successor coefficient a, current reflected zero gives a<=9. Its actual low-one emission gives b+10d=2a+1+beta, d=(a+1)/10. The next reflected zero gives b<=9; the next actual low-one emission 和 small final coefficient imply a in{0,1,4,9}. The a=9 case is retained: d=1,b=9, both next reflected cuts0, final coefficient9. Omitting this case would create a false exclusion.

The growing q equation simplifies to a+10*c=q_i, c=q_i/10, since the preceding coefficient is9 和 both surrounding reflected cuts are1. Reflection also gives q_i>=9. Thus q_i in{9,10,11,14}. The q_i=9 case restores the entire entry state at i+1, including q low0 和 both successor low-one/reflected-zero cuts. The other3 values retain their exact correlated profiles.

The second endpoint inducts on L-i. If the current coefficient is9, the actual state advances. At i+1=L the propagated q low0 contradicts the supplied growth carry q_L=1. Therefore the run has a first exit j<L with q_j in{10,11,14}; every preceding coefficient from i to j-1 is9. The full incoming carry state at the exit is retained in the public conclusion. This is a conditional transport theorem, not a resolution of P196.

Both full public statements are repeated in the imported audit. The3 physical helper bodies are copied exactly from accepted NineTailStep. No old proof is rerun; no native acceptance is claimed.

R1 replaces the unavailable le_rfl proof of i<=i with the already used omega tactic. The full point theorem, finite-exit statement 和 all carry reasoning are unchanged. Original run51845913423 is preserved as failed; this revision is source-only until its own strict native gate passes.
