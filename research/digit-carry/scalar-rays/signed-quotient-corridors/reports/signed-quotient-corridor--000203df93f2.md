# Signed quotient corridor and all-step near-pal prefix obstruction

## Scope and verification
The two standalone Lean modules were independently replayed by the root research worker with Lean 4.19.0 under strict warnings, followed by the official kernel replay. 
- `NearPalQuotientPrefix.lean` exact Git blob `6bc0284bd073952d39e68f18ba320ea9ca77d337`: 3 named endpoints PASS (rank bound, finite descent, no 11 transitions).
- `SignedQuotientCorridor.lean` exact Git blob `685ed2064c6d18d8196a61355b9b8c125f4ab9be`: 6 named endpoints PASS (local signed relation, prefix telescope, corridor, near-pal and pal equivalences, adjacent exact equality).
All printed axioms were standard. No sorry/admit/native_decide.
The finite prefix theorem is conditional on an explicit necessary prefix transition; the original numerical adapter is given below as a mathematical derivation, not claimed as a completed kernel theorem. No result here proves decimal Lychrel existence, the 196 conjecture, or excludes near-palindromic quotients only at growth checkpoints.

The accompanying JSON is the exact independent finite relation generator and 120-state/93-edge receipt, Git blob `981f58bbbac3b85cc7c42c0af26fdb25925985b4`.

## Mathematical adapter (not yet complete Lean replay)
All-original-step near-pal quotient obstruction: arithmetic adapter

Let K=n/11, m=width K, A(z)=digit polynomial K. Multiply by11: P(z)=(1+z)A(z)+(z−10)C(z), C(z)=sum c_(i+1) z^i, c binary. Product width m+1+g where g=c_(m+1). Reversing P at actual width and evaluating z=10 gives rev(n)=11*10^g rev(K)−99 C*, C*=sum c_(i+1)10^(m+g−1−i), the last term omitted if g=0 (its carry is zero). Thus K′=K+10^g rev(K)−9 C*. The sum of the first two terms is symmetric raw polynomial of width M=m+g. Let k_i=c_(m+g−i), raw q_i, signed carries b_0=0,b_(i+1)=floor((q_i−9k_i+b_i)/10), digit d_i=q_i−9k_i+b_i−10b_(i+1). Since q∈[0,18], k∈{0,1}, b∈{-1,0,1}; positivity gives b_M∈{0,1}. Actual K′ width m′; product overflow g′, actual original growth ε∈{0,1}; δ=m′−M=ε−g′∈{-1,0,1}. K′>K implies δ≥0 for g0.

If K and K′ both near-pal (reflected digits equal or {0,9}), source g1 forces leading9 and trailing a0 either0 or9. In virtual width M, q0=q_(M−1)=a0, k0=1,k_(M−1)=c1=0. If δ=-1 and a0=0, K′ same width m and >K forces leading9 but units1 not near-pal. If δ=-1,a0=9, top normalized raw coefficient ≥8 cannot drop. If δ=1,a0=9, new leading1 and units0 not near-pal. If δ=1,a0=0, top raw coefficient≤1 cannot generate new digit. Thus g1 forces δ0; g0 allows δ0/1 only.

Now source two outer pairs (a,A),(b,B), unit/high. Unknown inward high multiplication carry h∈{0,1}; c1=0,c2=(a+b)/10,h0=(A+B+h)/10,g=(A+h0)/10 (integer floor). For g0 q0=a+A,q1=b+B,k0=h0,k1=h. For g1 q0=a,q1=b+A,k0=1,k1=h0. Normalize low signed r0,r1 to d0,d1 as above. With reflected signed incoming u,v∈{-1,0,1}: δ0 high digits (q0+u,q1−9c2+v−10u); δ1,g0 high digits (1,q0+u−10). Positive leading and near-pal pairs imply exact finite next relation of cfe243e692b5f3a14da78cb08293051f738098ba. Width≥4 ensures two disjoint paired positions. 120 vertices, 93 edges, rank≤10 strictly decreasing; no 11 successive transitions, hence no 12 consecutive near-pal quotients. Exact finite graph source981f58bbbac3b85cc7c42c0af26fdb25925985b4. This is NOT a growth-only exclusion or Lychrel proof.

Additional global skew: at virtual raw output width M, prefix difference S_i mod9=(b0+bM)−(b_i+b_(M−i)) = bM−T_i. Use δ0 actual reflection, δ1 omit added leading1, δ−1 pad leading0. T_i∈[-2,2], recoverable uniquely from S. Composing actual N′=reverse-add(N) with N′=11K′ gives T_i+T_(i−1)=E_i−C_i∈[-2,2], E/C reflected binary carry sums. For δ0 both virtual product and addition widths M+1 coincide. δ−1 pad K′ leading0, product virtual width M+1 actual. δ1 omit new leading1 from K′ and N′; product raw skew gains −1 term, boundary multiplication carry into actual top=0 (both K′ and N′ lead1), offsets cancel. Thus adjacent corridor bound independent source.

