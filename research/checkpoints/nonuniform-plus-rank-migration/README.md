# Nonuniform paired-hole plus-rank migration

Finite variable-position actual original decimal bridge; no all-time claim.

Let P=10^r, X=10^m, Y=10X. Choose any nonzero padded r-digit H with H_0=H_(r−1)=0, support positions nonadjacent, strict paired positions j,r−2−j (distinct), with paired amplitudes in1..8 summing9 and absent pairs both0. Let J=rev_r H. Then H and J support disjoint (J support = H support shifted+1), so H+J+1 carry-free. d=r+2. Form raw pair sums h_i=9 except h_(j+2)=9−H_j. Define F digits LSD f0=5, MSD f_(d−1)=1; each special position k=j+2 has f_k=h_k, reflected position f_(d−1−k)=0; all remaining ordinary mirror pairs use equal digits0. E is defined by e_(d−1−i)=h_i−f_i. A=F+1. All are valid digits. Special positions and their immediately prior mirrored holes are disjoint by nonadjacency.

Actual aligned F+E raw sums: LSD13 starts carry, ordinary9 propagates, mirrored holes q=0 reset, next special q=18−H_j≥10 restarts, top5 stops. Thus reflected binary carry word B=R_(r+1)−D, D has ones at every j+1 for selected H_j (paired reflection). Exact 10H+J=9D; A+rev_d E=100(P−H), E+rev_d F−10^d=−1−J. The actual minus-factor coefficient relation A′−10a′+100E′=0 follows from 9B=10(P−H)−1−J. Therefore original N0=(X−1)(AX−E) maps exactly to N1=(Y+1)((P−H)Y−1−J). X≫P as in tested m≥3r+8. Since k=P−H is r digits (not r+1), this is actual F, unlike the no-hole G. Source leading1/units8; at N1 high cap k and reflected low r digits k−1 differ. The next actual G yields separated coefficients N2=A2 Y²+a2 Y+E2, with
  A2=2P−2H;
  a2=9P/10−2−2(H+J);
  E2=11·10^(r−v−1)−2(J+1), v=v10(H).
This follows from signed caps E=−(1+J),a=k−1−J>0 and padded reversal, using carry-free H+J+1 and rev_r(H−1)=P+J−11·10^(r−v−1). N2 leading1/units8, nonpal.

Scoped immediate next factor obstructions: for any plus factor 10^sY+1 requiring separated exact coefficient relation, A2−10^s a2+10^(2s)E2≡4 mod9 since a2≡7 and sum coefficients0. For minus rank+1 its exact relation reduces to H+10J=P/2+50·10^(r−v−1)−10. Strict mirror nonzero support valuation forces v=1; h=H/10 would be anti-pal width r−1 and also have offset paired sums0/9. Its top two zeros force low two9, and h_i+9−h_(i+2)∈{0,9} propagates9 through the whole tape, contradiction. For rank+s with s≥2, divisibility 10^(2s)|A2 implies v≥2s−1 (and r≥4s+1 from separated mirrored support). Then H+10^s J<0.101P, whereas the exact minus relation requires >0.44P (for the stated guards). Thus no immediate further pure plus/minus rank gain within this strict hole family. Later actual contact not excluded.

Run `bridge.js`. Exact independently root-replayed blob baada4200a7e5164d6a14cd0dc33208c13d7ccec PASS186 variable-position/amplitude pair masks,372 original FG clocks,558 safe physical rows. No recurrence claim.
