# Sharp normalized extreme-wall resource law (2027-01-01)

**Status:** all-width paper proof, executable differential controls and concrete reduced-reserve original integer replays. No new Lean kernel run, no infinite seed. This advances the verified finite nested recharge of commit 97c767e262f004b3acb68a906aac1a7b04043cb8; the base definitions in lean/P196/Foundations/LychrelDigitSums.lean are unchanged. See also affine-run-existence-20261231/README.md, asynchronous-two-stock-birth (c39dc1a2120fdaa5fee1de8d8e90a9ced9c2b688), and the latest sparse-return obstruction c21cdc4306f559f6079f440f84b065eab1a752d6. No claim that the following local theorem is new to the literature or absent from all other agents' work.

## Exact normalized wall theorem

Work in the same folded-pair coordinates as NestedZeroGluing.lean. Let an interior 18-to-0 wall be C, with every coefficient in 0..18, either empty or with first coefficient !=18 and last coefficient !=0. Put one guard on each side, q=[18]++C++[0]. The low carry entering q is 1, the high carry entering it from the right is 0, and the initial delayed high digit on G is 9. These are the full physical ports of interior stocks (not free carries). Write l_i,h_i for carries at cuts, lo_i=(q_i+l_i)%10, hi_i=(q_i+h_(i+1))%10, l_(i+1)=floor((q_i+l_i)/10), h_i=floor((q_i+h_(i+1))/10). Then Y_i=lo_i+hi_i on F; on G it is lo_i+hi_(i-1) with hi_(-1)=9. The terminal ports remain (0,0,0). This is the exact original folded column rule, with the overflow delay included.

Strip the maximal leading 18 and trailing 0 from Y, obtaining D. Let a,b count the stripped coefficients, respectively. The following holds for every finite normalized C, without any width restriction:

* F: a=h_1 in {0,1}; b=1-l_(|q|-1) in {0,1}.
* G: a=1 and b=0.
* Complementary 0-to-18 walls satisfy the identical loss law by q -> 18-q and bitwise complement of both carries and delayed digit.

Proof for F: the left guard emits 9+(8+h_1)=17+h_1, and the right guard emits l_(|q|-1). If the left guard is retained, its adjacent coefficient x cannot be <=8 (which would force h_1=0), or 18 (excluded by normalization). If x=9 its low digit is 0; if 10<=x<=17 its low digit is <=8 and high digit <=8. Thus the next output is not 18. If C is empty, the adjacent coefficient is the right guard and left retention is impossible. If the right guard is retained, the preceding coefficient x cannot be >=10, or 0 (excluded). For 1<=x<=8 the high digit is x, positive; for x=9 its high digit is 9. Thus its output is positive. For empty C right retention is impossible. These arguments exclude any additional stripping on either side. (For x=17 the high digit can be 8, as allowed.)

Proof for G: the left guard emits 9+9=18. Its next input x is not 18. For x<=8 the previous high digit is 8 and the new low digit is x+1, so their sum <=17. For x=9 the new low digit is 0. For 10<=x<=17 the new low digit is x-9<=8, and the previous high digit is 9, giving <=17. The empty case x=0 fits. At the right guard, the preceding coefficient x is nonzero (the left guard in the empty case). For 1<=x<=9 its high digit with right carry zero is positive. For 10<=x<=18 the low carry entering the right guard is 1. Hence the right guard output is positive. This proves exactly one stripped 18 and no stripped 0.

For complement, q'=18-q, c'=1-c gives floor((q'+c')/10)=1-floor((q+c)/10), and the digit becomes 9-(q+c)%10. Both emitted digits complement, including the G delayed digit. So the normalized-wall formulas transport directly to the opposite orientation.

## Resource theorem and constructive implication

The exact wall update is C -> D, with loss pair (ell,rho)=(1-a,1-b). In an actual composite H 18^R C 0^N I, assume H has the exact initial-to-hiPort Walk, I has the exact original ClockStep including Terminal and center, the shared growth bit is g, and R>=1,N>=2. The wall walk uses only the final 18 and first 0, and the spare zero bridges to I as in NestedZeroGluing. Keep the original head and inner output and strip exactly a and b from the wall output; the result is H' 18^(R-ell) D 0^(N-rho) I'. All carries, delay, true center and width are therefore unchanged from the physical gluing proof, not selected arbitrarily. The same safety proof holds if the inner path is SafeWord.

For a finite fixed calendar, let L=sum ell, Z=sum rho. They depend solely on C and the clock string and not on the independent stocks, head or inner parameters. Each loss is nonnegative. Reserve requirements L+r and Z+w (r>=1,w>=2) thus suffice for every intermediate step and give exact final reserves r,w. The original nested_path spends one on both sides every clock; this sharpens it. In particular L<=#F, #G<=Z<=T. Each step has |D|-|C|=ell+rho; summing gives exact |C_T|=|C_0|+L+Z. Consequently no isolated normalized extreme wall can repeat with bounded width under infinitely many growth clocks. Neither reservoir can be replenished by this isolated wall, even with arbitrary varying F/G. A true infinite renewal must merge/interact with another wall, switch away from extreme stocks, or otherwise leave these ports. This is an all-width obstruction, not a bounded search; it is not an exclusion of composite renewal.

## Application to synchronized nested recharge

Use the actual C9_2 from NestedMultiwallBirth.lean (54 coefficients). The proved shared calendar gs K consists of [0,0,0,1,0,0,0] then 24K+187 clocks with growth exactly t=0 mod4. T=24K+194 and G=6K+48. Hence for all K>=5, the source theorem in NestedVariableRecharge.lean admits the paper-level improvement v=6K+35+r+L(K), w_source=w+Z(K), where r>=1,w>=0, instead of adding T to both. Its endpoint has the same H19 and exact original inner endpoint; the outer wall is the deterministic normalized C_T, outer 18 reserve r and outer 0 reserve w+24. This follows by the preceding gluing induction with the already-certified head/inner paths; no new Lean proof is asserted. More conservatively, replace L by 18K+146 (the number of flats) for a uniform affine upper bound, allowing any excess to remain. The exact L and Z need not be affine.

| K | T | G | L | Z | final wall width | saved left | saved right |
|---:|---:|---:|---:|---:|---:|---:|---:|
|5|314|78|8|118|180|306|196|
|6|338|84|11|127|192|327|211|
|10|434|108|22|162|238|412|272|
|20|674|168|51|256|361|623|418|
|50|1394|348|144|529|727|1250|865|
|100|2594|648|297|989|1340|2297|1605|

These are exact local arithmetic replays, not asymptotic estimates. The improvement can materially reduce the cost of trying true contacts. It also rules out an attempt to recycle a single isolated wall without collision.

## Executable controls

Run node wall.js (source commit 25a5338efc8ee222490b740df90503c13c840922). Executed exact source before publishing: 493848 normalized local transitions (both orientations, both clocks, all normalized cores of length 0..4), 5000 whole-integer controls with both actual parities and both clocks. All passed. The finite controls do not replace the unrestricted proof above.

Additional direct integer replays use the original nine-clock seven-stock certificate input research/checkpoints/asynchronous-two-stock-birth/original-source-receipt.json and wall.js. The following exact code was run using that JSON and the published wall functions (execute as a function with P and wall,C0,realize in scope):

```js
function fold(st){let m=st.length>>1;return Array.from({length:m},(_,i)=>+st[i]+ +st[st.length-1-i])}
const rows=[];
for(const K of [5,6,10,20]){
 const gs=[0,0,0,1,0,0,0,...Array.from({length:24*K+187},(_,t)=>+(t%4===0))];let C=C0,L=0,R=0;
 for(const g of gs){const z=wall(C,g);C=z.C;L+=z.lossL;R+=z.lossR}
 const k=K-5,r=2,params=[0,6*K+35+r+L,R,0,6*k+4,0,3*k],base=P.rows[0].q;
 let q=[],j=0;for(let i=0;i<P.cuts.length;i++){let cut=P.cuts[i][0];q.push(...base.slice(j,cut),...Array(params[i]).fill(base[cut]));j=cut}q.push(...base.slice(j));
 let n=realize(q,null),seedDigits=n.toString().length,clocks=[1,0,0,0,1,0,0,0,1,...gs],pos=-1;
 for(let t=0;t<=clocks.length;t++){let st=n.toString(),rev=[...st].reverse().join("");if(st===rev)throw Error("palindrome "+K+"/"+t);
 if(t===9){let f=fold(st);pos=f.findIndex((x,i)=>x===C0[0]&&f.slice(i,i+C0.length).join()===C0.join());if(pos<0)throw Error("C0 missing");}
 if(t===clocks.length){let f=fold(st),p=pos-L;
 if(f.slice(p,p+C.length).join()!==C.join()||f.slice(p-r,p).some(x=>x!==18)||f.slice(p+C.length,p+C.length+24).some(x=>x!==0)||st.length%2!==1||st[st.length>>1]!=="1")throw Error("endpoint");
 rows.push({K,params,seedDigits,clocks:t,center:1,wallStart:p,wallLength:C.length,verified:true});break;}
 n+=BigInt(rev);if(n.toString().length-st.length!==clocks[t])throw Error("clock mismatch "+K+"/"+t)
 }
}
console.log(rows)
```

Actual results (all 1796 transitions, 1800 nonpalindromic rows):
K5 parameters [0,75,118,0,4,0,0], 1476-digit seed, 323 clocks, wall start213 width180.
K6 parameters [0,84,127,0,10,0,3], 1530-digit seed, 347 clocks, start219 width192.
K10 parameters [0,119,162,0,34,0,15], 1742-digit seed, 443 clocks, start243 width238.
K20 parameters [0,208,256,0,94,0,45], 2288-digit seed, 683 clocks, start303 width361.
Every original integer clock, endpoint wall, adjacent stock guard and actual central digit 1 passed. This test does not compare every endpoint inner cap independently; the paper argument uses the existing inner path theorem for those caps.

## Decisive remaining obligation

Use the exact normalized wall and much smaller reserve budgets to arrange a true collision with an adjacent Opp9/neutral wall while the inner recharge is still valid. Derive all-regime transfer back to a closed multiwall family, including the potentially zero reserve and actual contact. The isolated wall cannot do the regeneration by itself. No all-time witness, no bounded-root cover, no new Lean theorem.