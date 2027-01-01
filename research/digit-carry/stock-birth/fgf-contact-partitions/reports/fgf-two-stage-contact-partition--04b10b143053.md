# Exact two-stage physical contact partition for the FGF birth family (2027-01-01)

Status: unrestricted paper reduction, executed direct integer controls, no regenerative certificate and no Lean kernel run. Original definitions and Lean 4.19.0 pin were read from lean/P196/Foundations/LychrelDigitSums.lean and lean/lean-toolchain. Latest observed commit ac0dfedcac6c198365615723049111b73e31deec; repository README still says unresolved. Read affine-run-existence-20261231 (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), mixed-fgf-stock-birth-20270101 (blob 32e9f48458fa4d6ce4661009c31055a691bae8ae), and normalized-extreme-wall-erosion-20270101. This extends the specific FGF birth by a deterministic disjoint two-contact decomposition, rather than searching for bounded affine returns. No claim of priority over parallel research.

## Physical decomposition

Let the post-birth folded row be H 0^N C 18^M I, with N=2n,M=2m, n,m>=1, H=[5,1], C=[1,9], I=[6,2], true even center. Use actual carry passes on a word q: low pass starts with incoming l, high pass starts on the right with h. At each column x digit=(x+carry)%10 and outgoing carry=floor((x+carry)/10). For F pair emitted low and high digits at the same column; for G pair low digit with previous high digit, with delay 1 at the true exterior. At the true center, for odd input the low terminal carry k enters 2c+k, whose remainder is the actual emitted central digit and quotient is the high terminal carry. For even input the high terminal carry equals k. On G odd->even append the sum of the emitted center and last high digit; on G even->odd the last high digit is the new actual center. On F retain parity and the emitted center if odd.

Normalize H with last coefficient !=0, C with first !=0 and last !=18, I with first !=18; all three nonempty. When N,M>=2 there are disjoint guard words H0, 0C18, 18I. Their low starting ports are 0,0,1 respectively. High terminal ports of the first two are 0,1 respectively, fixed by the guard; the third is the actual center. The first guard determines the actual growth bit g via its high carry out of the head. For growth, delayed high digits of the three words are 1,0,9. These are exact physical ports, not independently selected. All unassigned stock columns emit the same coefficient as before under both clocks, since their two carry ports and delayed high digits are constant. Disjointness also holds at N=2 or M=2. Thus concatenation of the three local updates is exactly the original folded integer output.

Strip maximal trailing 0 from the first output (a stripped), leading 0 and trailing 18 from the middle output (b,d stripped), and leading 18 from the last output (e stripped). The resulting caps H',C',I' and true center are independent of N,M. Each of a,b,d,e is 0 or 1; on G they are respectively 0,1,0,1. Here b,d are the complement of the previously proved normalized extreme-wall rule. For the exterior suffix guard with stock 0, F retention requires low carry 0 into the guard. If retained, the adjacent nonzero input x cannot be >=10, and its high digit with incoming 0 is x (including x=9), so the previous output is nonzero. On G its guard output is positive: if x>=10 the low guard digit is 1; otherwise the previous high digit is x>0. The true head remains nonempty since its first output coefficient is positive. For the interior leading guard with stock 18, F retention requires high carry 1 into the guard. If retained, the next input x!=18 cannot be <=8; for x=9 its low digit is 0, and for 10<=x<=17 its low and high digits are at most 8. Hence the next output is not 18. On G the leading guard is 18 and the next output is not 18: x<=8 gives at most 8+9=17 if the preceding high digit is 8 and the low digit is x+1; x=9 gives low digit 0; 10<=x<=17 gives low digit <=8 and preceding high digit <=9. More explicitly, for x<=8 the previous high digit is 8 because x resets the high carry to 0. The interior remains nonempty. For the middle the earlier wall proof applies also to its complement; its width is nondecreasing since at most the two guard columns are removed. These arguments prove the stated strip bounds at arbitrary cap widths, not just checked examples.

Set u=2-a-b and v=2-d-e. The exact update is H' 0^(N-u) C' 18^(M-v) I'. Each loss is in {0,1,2}, and u=v=1 on G. The center is retained exactly by the rule above. No equality or ordering of N and M was assumed.

## Disjoint first-contact parameter cells

Iterate the autonomous cap map starting with the displayed H,C,I, even center, with cumulative nonnegative losses U_t,V_t starting at zero. Define t to be first contact when either residual reserve is <2. For t>=1 the cell is exactly
  2n>=U_(t-1)+2, 2m>=V_(t-1)+2,
and at least one of 2n<=U_t+1, 2m<=V_t+1.
Split this by which of the latter inequalities holds (left only, right only, both). Monotonicity proves no earlier contact; conversely every first contact is in exactly one such cell. The residuals N=2n-U_t, M=2m-V_t are nonnegative, including genuine zero-length faces, because one-step losses are at most two. Since U_t-U_(t-1)<=2 and similarly V, each contacting parameter has at most one admissible integer value in its interval. Thus each nonempty first-contact cell is a one-parameter half-line or a singleton. This is a countable disjoint partition; no finite number of cells has been shown sufficient.

For left-only contact concatenate H' 0^N C' as the new head, retain I', and keep the remaining 18 stock. For right-only contact retain H', concatenate C' 18^M I' as the new interior, and keep the remaining 0 stock. Both are normalized because C' starts !=0 and ends !=18. For simultaneous contact concatenate all caps and the two residual stocks. This is an exact contact operation on the actual row, not a new numerical seed or virtual carry assignment.

## Exact second-contact recursion

For a one-stock row A s^R B with s=0 or18, R>=2, A ending !=s and B beginning !=s, use guards As and sB. Put b=s/18. The outer guard has low input0 and high terminal b; the inner has low input b and actual true-center high terminal as above. Growth is again forced by the outer guard; delayed digits on G are 1 and 9b. Strip the trailing s of the exterior output (a), leading s of interior output (e). The previous exterior/interior proofs and coefficient-complement identity x->18-x, carry->1-carry, digit->9-digit apply to these local guard tests (not to the true head or center). They prove a,e<=1, a=0,e=1 on G. The exterior cannot become empty: for s=0 its head coefficient is positive; for s=18, G has head <=10. On F, if all exterior guard output coefficients were 18, every emitted low digit would be 9. Starting with low incoming zero, q=9 is then forced at each column and the outgoing low carry stays zero. At the final stock guard q=18 the low digit would instead be 8, a contradiction. Thus not all exterior output coefficients are 18. The interior cannot become empty since at most one guard coefficient is stripped. Thus R'=R-(2-a-e), independent of R. The exact safety flag compares the emitted low and paired high digits inside both guards, including the genuine extra pair on odd-to-even G. Remaining stock digits match, so no omitted pair can change this flag. The same cumulative-loss inequalities give a disjoint second-contact partition of each first-contact half-line; concatenate the remaining 0 or 1 guard stock at second contact. All formulas include exact physical parity and true center.

Every actual finite starting pair reaches first and second contact in finite time (unless simultaneous contact already ends the two-stage process). Indeed no contact implies bounded cumulative loss, each G spends one from each live stock, hence only finitely many G clocks. The actual positive integer would then increase strictly forever at fixed finite decimal width, impossible. This also proves that extending either stage's isolated cap trajectory without contact cannot supply a finite-seed Lychrel proof. It does not rule out regeneration after contact.

## Uniform safety before contact

For any original input with a folded coefficient 18, its next output is nonpalindromic. On F, equality of all paired digits implies l_i=h_(i+1) by injectivity of addition modulo10 on carry bits. Thus h_i=l_(i+1), and starting with l_0=h_0=0 forces all carry bits zero in order. A coefficient18 contradicts this. On G a palindromic output must have least digit1 matching the overflow digit1; hence first q=11 (growth requires q>=9). Inductively if previous q is 0 or11 then incoming low carry l_i is respectively 0 or1 and previous high digit is l_i+h_i. Equality forces q_i%10=h_i. The only physically compatible q_i are 0 or11 (q=1 resets h_i=0, q=10 resets h_i=1). Thus every ordinary folded input coefficient is 0 or11, excluding 18. This argument only needs necessary conditions and does not assume anything about the center. Hence all transitions up to and including first contact are safe, as are all subsequent one-stock transitions if the remaining stock is 18. For the remaining 0 case use the exact mismatch flag, not an assumed invariant. At the post-FGF birth starting row safety follows from the preceding checkpoint (or the canonical head pair 5,0 for an arbitrary realization).

## Executed controls and limitation

Executed the standalone Node audit below: 4,225 parameter pairs n,m=1..65; 299,179 actual integer transitions through first contact, all safe and exact; 2,047 left-only, 2,146 right-only, 32 simultaneous cases; max first-contact time 209. Checked 4,225 next clocks independently against full folded arithmetic. Then checked 302,836 original integer transitions through second contact including exact mismatch flags; 4,193 one-stock cells reached second contact, no palindrome in those checked transitions. These are differential controls, not proof of uniform second-stage safety in the 0-stock case. The first 20 autonomous physical growth bits are 01000010111000100110. Example cumulative losses at t=256: U=154,V=157, cap lengths 135,156,79, even. The paper formulas, unlike these tests, hold for arbitrary parameter and contact time.

Decisive unresolved obligation: after the second contact find an exact regeneration into a new safe two-stock or alternative closed family, or a finite contact-cell cover with such a renewal. The partition here is countable, and both tracked reserves are eventually exhausted for every finite seed. It is not a Lychrel witness. No Lean executable available locally; no Lean claim. Serotine not used.

## Reproduction (Node 22, no dependencies)

```js
const assert=require('node:assert/strict');
const rep=(q,n)=>Array(n).fill(q), eq=(a,b)=>assert.deepEqual(a,b);
function low(q,l){let d=[];for(let x of q){d.push((x+l)%10);l=Math.floor((x+l)/10)}return [d,l]}
function high(q,h){let d=[];for(let i=q.length-1;i>=0;i--){let x=q[i];d[i]=(x+h)%10;h=Math.floor((x+h)/10)}return [d,h]}
function pair(l,h,g,delay){return l.map((x,i)=>x+(g?(i?h[i-1]:delay):h[i]))}
function stripL(q,x){let i=0;while(q[i]===x)i++;return [q.slice(i),i]}
function stripR(q,x){let i=q.length;while(i&&q[i-1]===x)i--;return [q.slice(0,i),q.length-i]}
function advance(s){let {H,C,I,c}=s;
 assert(H.length&&H.at(-1)!==0&&C.length&&C[0]!==0&&C.at(-1)!==18&&I.length&&I[0]!==18);
 let q=[...H,0], [l]=low(q,0),[h,g]=high(q,0), [HH,a]=stripR(pair(l,h,g,1),0);
 assert(a<=1&&(!g||a===0)&&HH.length);
 q=[0,...C,18];[l]=low(q,0);[h]=high(q,1);let [CC,b]=stripL(pair(l,h,g,0),0),d;[CC,d]=stripR(CC,18);assert(b<=1&&d<=1&&(!g||(b===1&&d===0))&&CC.length);
 q=[18,...I];let z;[l,z]=low(q,1);let cent=c===null?null:(2*c+z)%10;[h]=high(q,c===null?z:Math.floor((2*c+z)/10));let P=pair(l,h,g,9);if(g&&c!==null)P.push(cent+h.at(-1));let [II,e]=stripL(P,18);assert(e<=1&&(!g||e===1)&&II.length);
 let cp=g?(c===null?h.at(-1):null):cent;
 return {H:HH,C:CC,I:II,c:cp,g,u:1-a+1-b,v:1-d+1-e};
}
function initial(){return {H:[5,1],C:[1,9],I:[6,2],c:null}}
function realize(q,c){return BigInt(q.map(x=>Math.min(x,9)).join('')+(c===null?'':c)+q.slice().reverse().map(x=>Math.max(0,x-9)).join(''))}
function material(s,N,M){return [...s.H,...rep(0,N),...s.C,...rep(18,M),...s.I]}
function actual(z){let str=String(z);let q=Array.from({length:str.length>>1},(_,i)=>+str[i]+ +str[str.length-1-i]);return {q,c:str.length%2?+str[str.length>>1]:null,str}}
function step(z){return z+BigInt(String(z).split('').reverse().join(''))}
let S=[initial()], U=[0],V=[0];for(let t=1;t<=256;t++){let s=advance(S.at(-1));S.push(s);U.push(U.at(-1)+s.u);V.push(V.at(-1)+s.v)}
function merge(s,N,M){if(N<2&&M>=2)return {H:[...s.H,...rep(0,N),...s.C],I:s.I,c:s.c,stock:18,R:M};if(M<2&&N>=2)return {H:s.H,I:[...s.C,...rep(18,M),...s.I],c:s.c,stock:0,R:N};return null}
function one(s){let {H,I,c,stock}=s,b=stock/18,delay=9*b;assert(H.length&&I.length&&H.at(-1)!==stock&&I[0]!==stock);
 let q=[...H,stock],[l]=low(q,0),[h,g]=high(q,b),[HH,a]=stripR(pair(l,h,g,1),stock);assert(a<=1&&(!g||a===0)&&HH.length);
 let mismatch=l.some((x,i)=>x!==(g?(i?h[i-1]:1):h[i]));
 q=[stock,...I];let k;[l,k]=low(q,b);let cent=c===null?null:(2*c+k)%10;[h]=high(q,c===null?k:Math.floor((2*c+k)/10));mismatch ||= l.some((x,i)=>x!==(g?(i?h[i-1]:delay):h[i]));
 let P=pair(l,h,g,delay);if(g&&c!==null){P.push(cent+h.at(-1));mismatch ||= cent!==h.at(-1)}let [II,e]=stripL(P,stock);assert(e<=1&&(!g||e===1)&&II.length);
 return {H:HH,I:II,c:g?(c===null?h.at(-1):null):cent,stock,R:s.R-(2-a-e),g,safe:mismatch};
}
let cases=[0,0,0],tests=0,steps=0,max=0,second=0,secondPal=0,secondContact=0;for(let n=1;n<=65;n++)for(let m=1;m<=65;m++){
 let t=1;while(2*n-U[t]>=2&&2*m-V[t]>=2)t++;
 assert(t<=256);let N=2*n-U[t],M=2*m-V[t];assert(N>=0&&M>=0);let kind=N<2?(M<2?2:0):1;cases[kind]++;
 let z=realize(material(S[0],2*n,2*m),null);
 for(let j=1;j<=t;j++){let width=String(z).length;z=step(z);let a=actual(z);assert(a.str!==a.str.split('').reverse().join(''));eq(a.q,material(S[j],2*n-U[j],2*m-V[j]));eq(a.c,S[j].c);eq(a.str.length-width,S[j].g);steps++}
 let q=material(S[t],N,M), c=S[t].c;let [l,k]=low(q,0),cent=c===null?null:(2*c+k)%10;let [h,g]=high(q,c===null?k:Math.floor((2*c+k)/10));let out=pair(l,h,g,1);if(g&&c!==null)out.push(cent+h.at(-1));let nc=g?(c===null?h.at(-1):null):cent;
 let a=actual(step(z));eq(a.q,out);eq(a.c,nc);tests++;max=Math.max(max,t);
 let w=merge(S[t],N,M);if(w){for(let j=0;w.R>=2&&j<512;j++){let width=String(z).length;w=one(w);z=step(z);let a=actual(z);eq(a.q,[...w.H,...rep(w.stock,w.R),...w.I]);eq(a.c,w.c);eq(a.str.length-width,w.g);eq(a.str!==a.str.split('').reverse().join(''),w.safe);second++;if(!w.safe)secondPal++;}if(w.R<2)secondContact++;}
}
console.log({cases,tests,steps,max,second,secondPal,secondContact,calendar:S.slice(1,21).map(s=>s.g).join(''),rows:[1,2,4,8,16,32,64,128,256].map(t=>[t,U[t],V[t],S[t].H.length,S[t].C.length,S[t].I.length,S[t].c])});
```
